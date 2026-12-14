import {row, evolve} from "./engine.mjs";

export const A = "00001000111000", B = A + "111111";
export const maxOps = 12;
const expand = word => Array.from(word, tile => tile === "A" ? A : B).join("");

// Store each function as its outputs in order on 0, 1, 2. The first visit
// in a breadth-first walk gives a shortest program, including [] for identity.
export function compileTrit(spec, outputs) {
  if (!Array.isArray(outputs) || outputs.length !== 3 || outputs.some(x => ![0,1,2].includes(x)))
    throw Error("Choose a trit output for each of 0, 1 and 2.");
  const target = outputs.join("");
  const seen = new Set(["012"]);
  const queue = [{map:[0,1,2], ops:[]}];
  for (const {map, ops} of queue) {
    if (map.join("") === target) return ops;
    for (const [name, [,table]] of Object.entries(spec.commands)) {
      const next = map.map(i => table[i]);
      const key = next.join("");
      if (seen.has(key)) continue;
      seen.add(key);
      queue.push({map: next, ops: [...ops, name]});
    }
  }
  throw new Error("No trit program produces this map.");
}

export function packet(spec, state, ops) {
  const {width, ticks, states, commands} = spec;
  if (!Number.isInteger(state) || !states[state]) throw Error("Choose a valid starting state.");
  if (!Array.isArray(ops) || ops.length > maxOps) throw Error(`Use up to ${maxOps} commands.`);
  const word = name => {
    if (typeof name !== "string" || !Object.hasOwn(commands, name))
      throw Error(`Choose commands from ${Object.keys(commands).join(", ")}.`);
    if (!/^[AB]+$/.test(commands[name][0])) throw Error("Unknown packet tile.");
    const bits = expand(commands[name][0]);
    if (bits.length !== width) throw Error("Incorrect packet width.");
    return bits;
  };

  // Command 1 touches the left edge of the state. Only the order of whole
  // commands reverses. row() indexes its left period outward from the patch.
  const program = ops.map(word).reverse().join("");
  const tail = word(Object.keys(commands)[0]);
  const seed = row(program + states[state], 0 - program.length, [...tail].reverse().join(""));
  const end = ops.length * ticks, shift = ticks - width, size = states[state].length;
  const sim = evolve(seed, end, ops.length * shift - 160, size + 160);
  const events = [];
  for (let k = 0; k <= ops.length; k++) {
    const tick = k * ticks, site = k ? k * shift : 0;
    const raw = sim.read(tick, site, size);
    const observed = states.indexOf(raw);
    // The table checks the physical observation. It never generates a row.
    const expected = k ? commands[ops[k-1]][1][events[k-1].state] : state;
    if (observed !== expected) throw Error(`Register check failed at tick ${tick}.`);
    events.push({tick, site, state: observed, raw});
  }

  // During a command, the interpolated reader and the packet's left edge
  // bound a visual guide. Decode a full state only at a checkpoint.
  const reader = t => Math.round(t * shift / ticks);
  const regions = t => {
    const x = reader(t);
    if (t === end) return [[x, size, "data"]];
    const start = events[Math.floor(t/ticks)].site - width + t % ticks;
    return [[start, x-start, "pulse"], [x, t%ticks ? 1 : size, "data"]];
  };
  return {...sim, spec, initial: state, ops: [...ops], events,
    checkpoints: events.map(e => e.tick), regions, span: 150,
    center: t => reader(t) + size/2};
}
