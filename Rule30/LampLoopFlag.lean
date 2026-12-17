import Rule30.LampLoopTurns

/-!
At an instruction with result one, the command flag at site five
is free to vary. Either choice preserves the gate, both register
copies, and the time of the next instruction. At most one choice
can produce a low result on that next instruction.
-/
namespace Rule30.Quick.LampLoop.Flag

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 20000000

/-- The selector uses the two operands and sites six through twelve.
The seven-bit address starts with the least significant bit on the
left. The pair of masks lists addresses for command zero and one. -/
def masks (a b : Bool) : Nat × Nat :=
  if a then (0x10101010101010101010101010101010,0x282828a8282828a8282828a8282828a8)
  else if b then (0x04040444040404440404044404040444,0xa8e8e8aaa8e8e8aaa8e8e8aae8e8e8a8)
  else (0,0x46474647464746474647464746474647)

def decode (a b c d e f g h i : Bool) : Option Bool :=
  let j := c.toNat + 2*d.toNat + 4*e.toNat + 8*f.toNat +
           16*g.toNat + 32*h.toNat + 64*i.toNat
  let m := masks a b
  if m.1.testBit j then some false else if m.2.testBit j then some true else none

def selector (u : Row) : Option Bool :=
  decode (u 3) (u 4) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12)

private def pick (x : Nat) : Option Bool :=
  decode (x.testBit 2) (x.testBit 3) (x.testBit 5) (x.testBit 6) (x.testBit 7)
    (x.testBit 8) (x.testBit 9) (x.testBit 10) (x.testBit 11)

/-- The wall sees a low site one and the NAND result is high.
Both the register input at two and the command at five are free. -/
abbrev Current (x : Nat) : Prop :=
  x.testBit 0=false ∧ nand (x.testBit 2) (x.testBit 3)=true

/-- Evolve an instruction row, whose wall starts at phase one. -/
def spread (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => Watched.tick (clock (t+1)) (spread x t)

def settle (x : Nat) := spread x 7

private theorem table : ∀ i : Fin 4, ∀ j : Fin 512, let x := 2*(i.val+4*j.val)
    Current x →
    (spread x 6).testBit 0=false ∧ Pace.Active (settle x) ∧
    (transferOf false (settle x)=true ↔ x.testBit 1=false ∧ pick x=some (x.testBit 4)) := by
  decide +kernel

variable {x y : Nat}

private theorem agree {n t : Nat} (a : Agree x y (n+t)) :
    Agree (spread x t) (spread y t) n := by
  induction t generalizing n with
  | zero => exact a
  | succ t ih =>
    rw [spread,spread]
    exact (ih (n:=n+1) (by rw [show n+1+t=n+(t+1) by omega];exact a)).tick _

private theorem transfer_eq (a : Agree x y 5) : transferOf false x=transferOf false y := by
  unfold transferOf transfer enable augend addend
  rw [a 0 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide)]

theorem check (h : Current x) :
    (spread x 6).testBit 0=false ∧ Pace.Active (settle x) ∧
    (transferOf false (settle x)=true ↔ x.testBit 1=false ∧ pick x=some (x.testBit 4)) := by
  let y := x%2^12
  have a : Agree x y 12 := Agree.truncate x 12
  have h' : Current y := by
    unfold Current
    rw [←a 0 (by decide),←a 2 (by decide),←a 3 (by decide)]
    exact h
  have c : Agree (spread x 6) (spread y 6) 6 := agree a
  have p : Agree (settle x) (settle y) 5 := agree a
  have l : y<4096 := Nat.mod_lt _ (by decide)
  have g : y%2=0 := by
    have p : ¬y%2=1 := by simpa using h'.1
    omega
  have r := table ⟨(y/2)%4,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at r
  rw [show 2*((y/2)%4+4*(y/8))=y by omega] at r
  have k : pick x=pick y := by
    unfold pick
    rw [a 2 (by decide),a 3 (by decide),a 5 (by decide),a 6 (by decide),a 7 (by decide),
      a 8 (by decide),a 9 (by decide),a 10 (by decide),a 11 (by decide)]
  rw [c 0 (by decide),transfer_eq p,k,a 1 (by decide),a 4 (by decide)]
  unfold Pace.Active Ready enable
  rw [p 0 (by decide),p 1 (by decide),p 2 (by decide)]
  exact r h'

theorem current (a : Pace.Active x) (e : Pace.answer (Pace.input x)=true) :
    Current (sweep x 1) := by
  have q := ((Pace.fires _).mp (Pace.read a).1).2
  rw [a.1.partial 1 (by decide)] at q
  rw [Pace.input,a.1.partial 1 (by decide)] at e
  exact ⟨q,e⟩

theorem advance (h : Current x) (d : Nat) (hd : d≤7) :
    run (state 1 x) d=state (d+1) (spread x d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),one,spread]
    intro e
    rw [show d=6 by omega]
    exact (check h).1

theorem pass (h : Current x) : run (state 1 x) 7=row (settle x) :=
  advance h 7 (by decide)

private theorem quiet : ∀ i : Fin 7, i.val>0 → ¬Pace.Sync (state (i.val+1) 0) := by
  unfold Pace.Sync
  decide +kernel

structure Immediate (v : Row) : Prop where
  start : Pace.clocked.fires v
  answer : Pace.answer v=true
  gateHit : (gate true).fires (run v 6)
  one : run v 7 1=true
  two : run v 7 2=true
  timing : ∀ t, 0<t → t≤8 → (Pace.clocked.fires (run v t) ↔ t=8)

theorem Immediate.computes {v : Row} (h : Immediate v) (a : v 2=false) :
    Pace.Computes v := by
  refine ⟨h.start,a,?_⟩
  rw [h.answer]
  exact ⟨h.gateHit,h.one,h.two,h.timing⟩

theorem immediate (h : Current x) : Immediate (state 1 x) := by
  have v := (check h).2.1
  have b : (spread x 6).testBit 1=true := by
    have q : (spread x 7).testBit 0=true := v.2
    rw [spread,Watched.tick_zero,(check h).1] at q
    simpa [localRule,clock] using q
  refine ⟨(Pace.fires _).mpr ⟨?_,h.1⟩,h.2,?_,?_,?_,?_⟩
  · unfold Pace.Sync
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [gate_iff,advance h 6 (by decide)]
    exact ⟨rfl,(check h).1,b⟩
  · rw [pass h];exact v.2
  · rw [pass h];exact v.1.1.trans v.2
  intro t lo hi
  change t≤8 at hi
  change _ ↔ t=8
  by_cases l : t<7
  · apply iff_of_false _ (by omega)
    rw [Pace.fires,advance h t (by omega)]
    exact fun p => quiet ⟨t,l⟩ lo p.1
  rw [show t=7+(t-7) by omega,run_add,pass h,Pace.timing v.1,
      show (t-7)/8=0 by omega,word,v.2,and_iff_left rfl]
  omega

theorem selects (h : Current x) :
    transferOf false (settle x)=true ↔
      state 1 x 2=false ∧ selector (state 1 x)=some (state 1 x 5) :=
  (check h).2.2

end Rule30.Quick.LampLoop.Flag
