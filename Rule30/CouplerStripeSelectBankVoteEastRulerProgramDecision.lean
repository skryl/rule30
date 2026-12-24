import Rule30.CouplerStripeSelectBankVoteEastRulerProgramFlip
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramRestore

/-! Each common launch reads the prescribed program,
then a new counter word. The first mismatch with the reference
names the physical marker at the following clock. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Selected (x : Row) (u : Nat → Bool) (n s : Nat) (q : Nat → Point)
    (m k : Nat) (r : Point) : Prop where
  program : Executed x u n (s*m)
  next : Bridge.Ready x r
  time : r.tick=s*(m+1)
  marker : Bridge.marker r=Bridge.marker (q k)
  slot : r.slot=(q k).slot
  side : r.side=(q k).side
  word : Disagrees (data x n s q) m k
  timing : Disagrees (times x n s q) m k
  scan : Link x r.tick r.slot r.side
  write : Bridge.output x (high n) r 0=right x (r.tick+1) (Depth.slot r.slot)
  chain : Chain x (high n) (Depth.slot r.slot) (Bridge.first r)

variable {x : Row} {n s m k i d : Nat} {q : Nat → Point} {u : Nat → Bool} {r : Point}

theorem choose (v : Holds x u n) (a : Ranks x s q) (e : m+1=2^k*(2*d+1)) :
    Selected x u n s q m k (send (q k) d) := by
  obtain ⟨b,c⟩ := digits a v.toLayout
  have y := sent v.seed (a.ready k) d
  have z := launch v.seed y
  refine ⟨restored v a.clock m,y,?_,rfl,rfl,rfl,b.changes.compare e,c.changes.compare e,
    z,?_,Bridge.chain v.seed y⟩
  · simp only [send,a.time,pulse,e,Nat.mul_assoc]
  rw [instant y]
  exact z.answer

theorem Selected.test (u' : Selected x u n s q m k r) (a : Ranks x s q)
    (v : Layout x n) (l : i≤k) :
    right x r.tick (Bridge.marker (q i))=decide (i=k) := by
  have y : Visit x r.tick r.slot r.side := u'.next
  rcases Nat.eq_or_lt_of_le l with l|l
  · subst i
    rw [←u'.marker,decide_eq_true rfl]
    exact y.gap.mark
  rw [decide_eq_false (Nat.ne_of_lt l)]
  have z := a.far v.seed l
  rw [←u'.marker] at z
  exact y.gap.clear _ z (by have := a.deep v.seed i;omega)

theorem Selected.gate (b : Selected x u n s q m k r) (a : Ranks x s q)
    (v : Layout x n) (l : i≤k) :
    let f := data x n s q
    let g := times x n s q
    let mark := right x r.tick (Bridge.marker (q i))
    mark=(f m i ^^ reference f i) ∧ mark=(g m i ^^ reference g i) := by
  dsimp only
  rw [b.test a v l,b.word.copy l,b.timing.copy l]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
