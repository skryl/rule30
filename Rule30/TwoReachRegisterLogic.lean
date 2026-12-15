import Rule30.TwoReachRegisterEdit

/-!
Compose independent live questions without reading the result back
into the compiler. The same device is re-used with different cycle
polarities. A four-way match costs four copies of each source.
-/
namespace Rule30.Two.Reach.Register
open Feedback.Five (State Device)
open Barrington (Cycle)

namespace Test

private def out (q : Cycle) (s : State) : State := match q with
  | .a => s
  | .ai => [0,4,3,2,1][s.val]!
  | .b => [0,2,1,4,3][s.val]!
  | .bi => [0,3,4,1,2][s.val]!
  | .c => [0,3,1,2,4][s.val]!
  | .ci => [0,4,2,1,3][s.val]!

private def into (q : Cycle) (s : State) : State := match q with
  | .c => [0,2,3,1,4][s.val]!
  | .ci => [0,3,2,4,1][s.val]!
  | q => out q s

private theorem conjugate (q : Cycle) (s : State) (b : Bool) :
    out q (Cycle.a.effect b (into q s))=q.effect b s := by
  cases q <;> decide +revert +kernel

def rotate (x : Test) (q : Cycle) :=
  (Device.map (into q)).seq (x.device.seq (Device.map (out q)))

theorem action (x : Test) (q : Cycle) (s : State) : (x.rotate q).action s=q.effect x.bit s := by
  rw [rotate,Device.apply_seq,Device.apply_seq,Device.apply_map,Device.apply_map,x.controls]
  exact conjugate q s x.bit

def agree (x : Test) (b : Bool) : Test where
  device := if b then x.rotate .a else
    (Device.map (into .ai)).seq (x.device.seq (Device.map (Cycle.a.turn ∘ out .ai)))
  bit := x.bit == b
  controls := by
    intro s
    cases b
    · simp only [Bool.false_eq_true,if_false,Device.apply_seq,Device.apply_map,
        Function.comp_apply]
      rw [x.controls,conjugate]
      change Cycle.a.turn (Cycle.a.rev.effect x.bit s)=_
      rw [Cycle.invert]
      cases x.bit <;> rfl
    simp only [if_true,action]
    cases x.bit <;> rfl

def both (x y : Test) : Test where
  device := (x.rotate .ci).seq ((y.rotate .bi).seq ((x.rotate .c).seq (y.rotate .b)))
  bit := x.bit && y.bit
  controls := by
    intro s
    simp only [Device.apply_seq,action]
    exact Cycle.commutator .a x.bit y.bit s

theorem rotate_cost (x : Test) (q : Cycle) : (x.rotate q).cost=20+x.device.cost := by
  rw [rotate,Device.cost_seq,Device.cost_seq,Device.cost_map,Device.cost_map]
  omega

theorem agree_cost (x : Test) (b : Bool) : (x.agree b).device.cost=20+x.device.cost := by
  cases b
  · simp only [agree,Bool.false_eq_true,if_false,Device.cost_seq,Device.cost_map]
    omega
  exact x.rotate_cost .a

theorem both_cost (x y : Test) :
    (x.both y).device.cost=80+2*x.device.cost+2*y.device.cost := by
  simp only [both,Device.cost_seq,rotate_cost]
  omega

end Test

structure Card where
  tests : Reg → Test
  target : Reg → Bool → Reg

namespace Card

def step (c : Card) (s : Reg) := c.target s (c.tests s).bit

def guard (c : Card) (m : Nat) :=
  let u := fun s : Reg => (c.tests s).agree (m.testBit s.val)
  ((u 0).both (u 1)).both ((u 2).both (u 3))

def pack (a b c d : Bool) : Nat :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat

def key (c : Card) := pack (c.tests 0).bit (c.tests 1).bit (c.tests 2).bit (c.tests 3).bit

private theorem packed (a b c d : Bool) (m : Fin 16) :
    (((a==m.val.testBit 0) && (b==m.val.testBit 1)) &&
      ((c==m.val.testBit 2) && (d==m.val.testBit 3)))=true ↔ pack a b c d=m.val := by
  decide +revert +kernel

theorem guard_iff (c : Card) (m : Nat) (h : m<16) :
    (c.guard m).bit=true ↔ c.key=m :=
  packed _ _ _ _ ⟨m,h⟩

theorem key_lt (c : Card) : c.key<16 := by
  have h : ∀ a b d e, pack a b d e<16 := by decide
  exact h _ _ _ _

theorem read (c : Card) (s : Reg) : c.key.testBit s.val=(c.tests s).bit := by
  have h : ∀ (a b d e : Bool) (s : Reg), (pack a b d e).testBit s.val=[a,b,d,e][s.val]! := by
    decide +kernel
  rw [key,h]
  have all : ∀ s : Reg, s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by decide
  rcases all s with rfl|rfl|rfl|rfl <;> rfl

def slot (c : Card) (m : Nat) : Instruction :=
  ⟨c.guard m,fun b s => if b then c.target s (m.testBit s.val) else s⟩

theorem select (c : Card) (s : Reg) {m : Nat} (h : m<16) :
    (c.slot m).step s=if c.key=m then c.step s else s := by
  change (if (c.guard m).bit=true then c.target s (m.testBit s.val) else s)=_
  simp only [c.guard_iff _ h]
  split
  next k => rw [←k,read];rfl
  rfl

def cost (c : Card) :=
  82+6*(720+4*((c.tests 0).device.cost+(c.tests 1).device.cost+
    (c.tests 2).device.cost+(c.tests 3).device.cost))

theorem slot_cost (c : Card) (m : Nat) : (c.slot m).length=c.cost := by
  simp only [Instruction.length,slot,guard,Test.both_cost,Test.agree_cost,cost]
  omega

end Card
end Rule30.Two.Reach.Register
