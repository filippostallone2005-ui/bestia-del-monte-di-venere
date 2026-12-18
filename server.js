'use strict';
const express = require('express');
const http = require('http');
const path = require('path');
const crypto = require('crypto');
const { Server } = require('socket.io');

const app = express();
const server = http.createServer(app);
const io = new Server(server);
app.get('/', (req, res) => res.sendFile(path.join(__dirname, 'index.html')));
const PORT = process.env.PORT || 3000;

// ---------- Impostazioni ----------
const START_CENTS = 1000;   // saldo iniziale: 10 euro
const CARTARO_CENTS = 30;   // il cartaro mette 30 centesimi a ogni mano
const MIN_PLAYERS = 3;
const MAX_PLAYERS = 6;
// Il cartaro passa a chi gli sta a sinistra (senso orario) mentre si gioca verso destra.
// I giocatori sono in ordine di gioco (verso destra): il cartaro successivo e' quello PRIMA nella lista.
// Se da voi il cartaro passa nello stesso verso del gioco, metti +1.
const DEALER_STEP = -1;

// ---------- Carte napoletane ----------
const SUITS = ['spade', 'coppe', 'denari', 'bastoni'];
const RANK_NAMES = { 1: 'Asso', 2: '2', 3: '3', 4: '4', 5: '5', 6: '6', 7: '7', 8: 'Fante', 9: 'Cavallo', 10: 'Re' };
const STRONGEST_FIRST = [1, 3, 10, 9, 8, 7, 6, 5, 4, 2];
const strength = r => 10 - STRONGEST_FIRST.indexOf(r);
const cardName = c => `${RANK_NAMES[c.r]} di ${c.s}`;
const cid = c => `${c.s}-${c.r}`;
const euro = c => `${(c / 100).toFixed(2).replace('.', ',')} €`;

function makeDeck() {
  const d = [];
  for (const s of SUITS) for (let r = 1; r <= 10; r++) d.push({ s, r });
  return d;
}
function shuffle(a) {
  for (let i = a.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}
function sortHand(cards) {
  const o = { spade: 0, coppe: 1, denari: 2, bastoni: 3 };
  return [...cards].sort((a, b) => o[a.s] - o[b.s] || strength(b.r) - strength(a.r));
}

// ---------- Stanze ----------
const rooms = new Map();

function newCode() {
  const L = 'ABCDEFGHJKLMNPQRSTUVWXYZ';
  for (;;) {
    let c = '';
    for (let i = 0; i < 4; i++) c += L[crypto.randomInt(L.length)];
    if (!rooms.has(c)) return c;
  }
}
const pl = (room, id) => room.players.find(p => p.id === id);
const say = (room, text) => { room.log.push(text); if (room.log.length > 80) room.log.shift(); };
const pay = (room, p, amt) => { p.balance -= amt; room.pot += amt; };
const receive = (room, p, amt) => { p.balance += amt; room.pot -= amt; };
const cleanName = n => String(n || '').replace(/\s+/g, ' ').trim().slice(0, 16);

function newPlayer(name) {
  return { id: crypto.randomUUID(), name, sock: null, balance: START_CENTS };
}

// ---------- Flusso della mano ----------
function startHand(room) {
  const dealer = room.players[room.dealer];
  pay(room, dealer, CARTARO_CENTS);
  room.hand = { decisions: {}, table: [], lastTrick: null };
  room.phase = 'mode';
  room.result = null;
  say(room, `${dealer.name} è il cartaro e mette ${euro(CARTARO_CENTS)} nel piatto. Il piatto è di ${euro(room.pot)}.`);
}

function dealHand(room, mode) {
  const h = room.hand;
  h.mode = mode;
  const deck = shuffle(makeDeck());
  h.hands = {};
  for (const p of room.players) h.hands[p.id] = [deck.pop(), deck.pop(), deck.pop()];
  h.briscola = deck.pop();
  h.revealed = mode === 'normale';
  h.deck = deck;
  const n = room.players.length;
  h.decideOrder = [];
  for (let i = 1; i <= n; i++) h.decideOrder.push(room.players[(room.dealer + i) % n].id);
  h.decideIdx = 0;
  room.phase = 'deciding';
  say(room, mode === 'normale'
    ? `Briscola normale: la briscola è ${cardName(h.briscola)}.`
    : 'Briscola al buio: si decide prima di vedere la briscola.');
}

function decide(room, pid, enter) {
  const h = room.hand;
  h.decisions[pid] = !!enter;
  say(room, `${pl(room, pid).name} ${enter ? 'entra' : 'passa'}.`);
  h.decideIdx++;
  if (h.decideIdx >= h.decideOrder.length) resolveDecisions(room);
}

function resolveDecisions(room) {
  const h = room.hand;
  h.revealed = true;
  if (h.mode === 'buio') say(room, `Tutti hanno deciso: la briscola è ${cardName(h.briscola)}.`);
  const entered = h.decideOrder.filter(id => h.decisions[id]);
  if (entered.length === 0) {
    room.result = {
      type: 'nessuno', title: 'Nessuno è entrato',
      detail: `Il piatto resta di ${euro(room.pot)} e passa al prossimo cartaro.`
    };
    room.phase = 'results';
    say(room, 'Nessuno è entrato.');
    return;
  }
  h.entered = entered;
  h.dottore = null;
  if (entered.length === 1) {
    const dId = h.decideOrder.find(id => id !== entered[0]);
    h.dottore = dId;
    h.hands[dId] = [h.deck.pop(), h.deck.pop(), h.deck.pop()];
    say(room, `Entra solo ${pl(room, entered[0]).name}: ${pl(room, dId).name} fa il dottore, pesca 3 carte nuove e gioca contro di lui.`);
  }
  h.playOrder = h.decideOrder.filter(id => entered.includes(id) || id === h.dottore);
  h.won = Object.fromEntries(h.playOrder.map(id => [id, 0]));
  h.trickNo = 1;
  room.phase = 'playing';
  startTrick(room, h.playOrder[0]);
}

function startTrick(room, leaderId) {
  const h = room.hand;
  const i = h.playOrder.indexOf(leaderId);
  h.turnOrder = h.playOrder.slice(i).concat(h.playOrder.slice(0, i));
  h.table = [];
}

function violation(h, hand, card) {
  const bs = h.briscola.s;
  if (h.table.length === 0) {
    const asso = hand.find(c => c.s === bs && c.r === 1);
    if (asso && !(card.s === bs && card.r === 1)) {
      return `era primo di mano e aveva l'Asso di ${bs}, che andava giocato per primo, ma ha giocato ${cardName(card)}`;
    }
    return null;
  }
  const ls = h.table[0].card.s;
  const same = hand.find(c => c.s === ls);
  if (same) {
    return card.s !== ls ? `doveva rispondere a ${ls} (aveva ${cardName(same)}) ma ha giocato ${cardName(card)}` : null;
  }
  const bri = hand.find(c => c.s === bs);
  if (bri && card.s !== bs) {
    return `non aveva ${ls} ma aveva una briscola (${cardName(bri)}), invece ha giocato ${cardName(card)}`;
  }
  return null;
}

function playCard(room, pid, cardId) {
  if (room.phase !== 'playing') return 'Non è il momento di giocare.';
  const h = room.hand;
  if (h.turnOrder[h.table.length] !== pid) return 'Non è il tuo turno.';
  const hand = h.hands[pid];
  const idx = hand.findIndex(c => cid(c) === cardId);
  if (idx < 0) return 'Carta non valida.';
  const card = hand[idx];
  const reason = violation(h, hand, card);
  h.table.push({ id: pid, card });
  const p = pl(room, pid);
  if (reason) {
    const P = room.pot;
    pay(room, p, P);
    room.result = {
      type: 'errore',
      title: `${p.name} va in bestia`,
      detail: `${p.name} ${reason}.`,
      extra: `La mano è annullata e nessuno vince. ${p.name} paga ${euro(P)}: il piatto sale a ${euro(room.pot)}.`,
      revealed: { name: p.name, cards: sortHand(hand), played: cid(card) },
      deltas: [{ name: p.name, delta: -P }]
    };
    room.phase = 'results';
    say(room, `${p.name} gioca ${cardName(card)} e va in bestia: ${reason}.`);
    return null;
  }
  hand.splice(idx, 1);
  say(room, `${p.name} gioca ${cardName(card)}.`);
  if (h.table.length === h.turnOrder.length) resolveTrick(room);
  return null;
}

function trickWinner(table, bs) {
  let best = table[0];
  for (const t of table.slice(1)) {
    if (t.card.s === best.card.s) {
      if (strength(t.card.r) > strength(best.card.r)) best = t;
    } else if (t.card.s === bs) {
      best = t;
    }
  }
  return best.id;
}

function resolveTrick(room) {
  const h = room.hand;
  const winner = trickWinner(h.table, h.briscola.s);
  h.won[winner]++;
  h.lastTrick = { plays: h.table.map(t => ({ id: t.id, card: t.card })), winnerId: winner };
  say(room, `${pl(room, winner).name} fa la mano (${h.trickNo}/3).`);
  if (h.trickNo >= 3) {
    h.table = [];
    endHand(room);
  } else {
    h.trickNo++;
    startTrick(room, winner);
  }
}

function endHand(room) {
  const h = room.hand;
  if (h.dottore && h.won[h.dottore] === 3) {
    room.phase = 'dottore_choice';
    say(room, `${pl(room, h.dottore).name} ha vinto tutte e tre le mani: può mandare in bestia ${pl(room, h.entered[0]).name}.`);
    return;
  }
  settle(room, false);
}

function settle(room, sendBestia) {
  const h = room.hand;
  const P = room.pot;
  const ids = h.playOrder;
  let bestie = ids.filter(id => h.won[id] === 0);
  if (h.dottore && h.won[h.dottore] === 3 && !sendBestia) bestie = [];
  const delta = Object.fromEntries(ids.map(id => [id, 0]));
  for (const id of ids) {
    const w = h.won[id];
    if (w > 0) { const amt = Math.round(P * w / 3); receive(room, pl(room, id), amt); delta[id] += amt; }
  }
  for (const id of bestie) { pay(room, pl(room, id), P); delta[id] -= P; }
  const names = bestie.map(id => pl(room, id).name).join(', ');
  room.result = {
    type: 'fine',
    title: 'Mano finita',
    detail: `Piatto da ${euro(P)}.` + (bestie.length ? ` In bestia: ${names}.` : ''),
    deltas: ids.map(id => ({ name: pl(room, id).name, tricks: h.won[id], delta: delta[id] })),
    extra: bestie.length
      ? `Nel piatto restano ${euro(room.pot)}, più i ${euro(CARTARO_CENTS)} del prossimo cartaro.`
      : `Il piatto è vuoto: il prossimo cartaro riparte da ${euro(CARTARO_CENTS)}.`
  };
  room.phase = 'results';
  say(room, `Mano finita. ${bestie.length ? 'In bestia: ' + names + '.' : 'Nessuno va in bestia.'}`);
}

function nextHand(room) {
  const n = room.players.length;
  room.dealer = (room.dealer + DEALER_STEP + n) % n;
  startHand(room);
}

// ---------- Vista per ogni giocatore ----------
function view(room, pid) {
  const h = room.hand;
  const dealerId = room.phase === 'lobby' ? null : room.players[room.dealer].id;
  const active = h && ['mode', 'deciding', 'playing', 'dottore_choice', 'results'].includes(room.phase);
  const myHand = active && room.phase !== 'results' && h.hands && h.hands[pid] ? sortHand(h.hands[pid]) : [];
  return {
    code: room.code, phase: room.phase, me: pid, hostId: room.hostId, pot: room.pot,
    dealerId,
    players: room.players.map(p => ({
      id: p.id, name: p.name, balance: p.balance, online: !!p.sock,
      isDealer: p.id === dealerId,
      isDottore: !!(active && h.dottore === p.id),
      decision: active && p.id in h.decisions ? h.decisions[p.id] : null,
      won: active && h.won && h.won[p.id] !== undefined ? h.won[p.id] : null
    })),
    mode: active ? h.mode || null : null,
    briscola: active && h.briscola && h.revealed ? h.briscola : null,
    briscolaHidden: !!(active && h.briscola && !h.revealed),
    myHand,
    inPlay: !!(active && (h.playOrder ? h.playOrder.includes(pid) : true)),
    deciderId: room.phase === 'deciding' ? h.decideOrder[h.decideIdx] : null,
    turnId: room.phase === 'playing' ? h.turnOrder[h.table.length] : null,
    table: active ? h.table.map(t => ({ id: t.id, card: t.card })) : [],
    lastTrick: active ? h.lastTrick : null,
    trickNo: active && h.trickNo ? h.trickNo : null,
    dottoreChoice: room.phase === 'dottore_choice'
      ? { dottoreId: h.dottore, targetId: h.entered[0] } : null,
    result: room.phase === 'results' ? room.result : null,
    log: room.log.slice(-40)
  };
}

function broadcast(room) {
  room.touched = Date.now();
  for (const p of room.players) if (p.sock) io.to(p.sock).emit('state', view(room, p.id));
}

// ---------- Socket ----------
io.on('connection', socket => {
  const attach = (room, p) => {
    if (p.sock && p.sock !== socket.id) io.to(p.sock).emit('err', 'Sei entrato da un altro dispositivo.');
    p.sock = socket.id;
    socket.data = { code: room.code, pid: p.id };
  };
  const act = (fn) => {
    const room = rooms.get(socket.data && socket.data.code);
    const p = room && pl(room, socket.data.pid);
    if (!room || !p) return socket.emit('err', 'Non sei in nessun tavolo.');
    const e = fn(room, p);
    if (e) socket.emit('err', e);
    broadcast(room);
  };

  socket.on('create', (d, cb) => {
    const name = cleanName(d && d.name);
    if (!name) return cb && cb({ ok: false, error: 'Scrivi il tuo nome.' });
    const room = { code: newCode(), players: [], phase: 'lobby', dealer: 0, pot: 0, log: [], hand: null, result: null, hostId: null, touched: Date.now() };
    const p = newPlayer(name);
    room.players.push(p);
    room.hostId = p.id;
    rooms.set(room.code, room);
    say(room, `${name} ha aperto il tavolo.`);
    attach(room, p);
    cb && cb({ ok: true, code: room.code, token: p.id });
    broadcast(room);
  });

  socket.on('join', (d, cb) => {
    const room = rooms.get(String((d && d.code) || '').toUpperCase().trim());
    if (!room) return cb && cb({ ok: false, error: 'Tavolo non trovato. Controlla il codice.' });
    let p = d.token && pl(room, d.token);
    if (!p) {
      const name = cleanName(d.name);
      if (!name) return cb && cb({ ok: false, error: 'Scrivi il tuo nome.' });
      if (!['lobby', 'results'].includes(room.phase)) return cb && cb({ ok: false, error: 'C\'è una mano in corso: puoi sederti tra una mano e l\'altra.' });
      if (room.players.length >= MAX_PLAYERS) return cb && cb({ ok: false, error: `Il tavolo è pieno (massimo ${MAX_PLAYERS}).` });
      if (room.players.some(x => x.name.toLowerCase() === name.toLowerCase())) return cb && cb({ ok: false, error: 'Questo nome è già al tavolo.' });
      p = newPlayer(name);
      room.players.push(p);
      say(room, `${name} si siede al tavolo con ${euro(START_CENTS)}.`);
    }
    attach(room, p);
    cb && cb({ ok: true, code: room.code, token: p.id });
    broadcast(room);
  });

  socket.on('start', () => act((room, p) => {
    if (p.id !== room.hostId) return 'Solo chi ha aperto il tavolo può iniziare.';
    if (room.phase !== 'lobby') return 'La partita è già iniziata.';
    if (room.players.length < MIN_PLAYERS) return `Servono almeno ${MIN_PLAYERS} giocatori.`;
    room.dealer = crypto.randomInt(room.players.length);
    startHand(room);
  }));

  socket.on('mode', d => act((room, p) => {
    if (room.phase !== 'mode') return 'Non è il momento di scegliere la modalità.';
    if (room.players[room.dealer].id !== p.id) return 'La modalità la sceglie il cartaro.';
    if (!['normale', 'buio'].includes(d && d.mode)) return 'Modalità non valida.';
    dealHand(room, d.mode);
  }));

  socket.on('decide', d => act((room, p) => {
    if (room.phase !== 'deciding') return 'Non è il momento di decidere.';
    if (room.hand.decideOrder[room.hand.decideIdx] !== p.id) return 'Non tocca a te decidere.';
    decide(room, p.id, d && d.enter);
  }));

  socket.on('play', d => act((room, p) => playCard(room, p.id, String(d && d.cardId))));

  socket.on('dottore', d => act((room, p) => {
    if (room.phase !== 'dottore_choice' || room.hand.dottore !== p.id) return 'Non puoi farlo ora.';
    const send = !!(d && d.send);
    if (send) say(room, `${p.name} manda in bestia ${pl(room, room.hand.entered[0]).name}.`);
    else say(room, `${p.name} lascia stare.`);
    settle(room, send);
  }));

  socket.on('next', () => act((room) => {
    if (room.phase !== 'results') return 'La mano non è ancora finita.';
    nextHand(room);
  }));

  socket.on('abort', () => act((room, p) => {
    if (p.id !== room.hostId) return 'Solo chi ha aperto il tavolo può interrompere la mano.';
    if (!['mode', 'deciding', 'playing', 'dottore_choice'].includes(room.phase)) return 'Non c\'è nessuna mano da interrompere.';
    room.result = { type: 'interrotta', title: 'Mano interrotta', detail: `Nessuno vince o paga. Il piatto resta di ${euro(room.pot)}.` };
    room.phase = 'results';
    say(room, 'La mano è stata interrotta.');
  }));

  socket.on('disconnect', () => {
    const room = rooms.get(socket.data && socket.data.code);
    const p = room && pl(room, socket.data.pid);
    if (p && p.sock === socket.id) { p.sock = null; broadcast(room); }
  });
});

setInterval(() => {
  const limit = Date.now() - 6 * 3600 * 1000;
  for (const [code, r] of rooms) if (r.touched < limit && r.players.every(p => !p.sock)) rooms.delete(code);
}, 30 * 60 * 1000);

server.listen(PORT, () => console.log(`La Bestia del Monte di Venere in ascolto sulla porta ${PORT}`));
