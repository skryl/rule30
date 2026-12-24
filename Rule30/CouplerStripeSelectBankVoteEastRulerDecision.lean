import Rule30.CouplerStripeSelectBankVoteEastRulerDigits
import Rule30.CouplerStripeSelectBankVoteEastRulerReference

/-! On every turn the first mismatches of two
separately readable words predict the same actual scan. Each
possible first mismatch recurs without bound. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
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

structure Reads (x : Row) (j : Nat) (p : Point) (q : Nat → Point)
    (m k : Nat) (r : Point) : Prop where
  source : Bridge.Ready x (send p m)
  destination : Bridge.Ready x r
  time : r.tick=arrival p m
  marker : Bridge.marker r=Bridge.marker (q k)
  slot : r.slot=(q k).slot
  side : r.side=(q k).side
  word : Disagrees (answers x j p q) m k
  timing : Disagrees (flags x j p q) m k

variable {x : Row} {j m k u : Nat} {p r : Point} {q : Nat → Point}

theorem read (a : Levels x p q) (h : Seed x j) (e : m+1=2^k*(2*u+1)) :
    Reads x j p q m k (send (q k) u) := by
  obtain ⟨b,c⟩ := a.digits h
  refine ⟨sent h a.start m,sent h (a.visits k) u,?_,rfl,rfl,rfl,
    b.changes.compare e,c.changes.compare e⟩
  simp only [send,arrival,a.times,pulse,e,Nat.mul_assoc]

theorem Levels.round (a : Levels x p q) (h : Seed x j) (m : Nat) :
    ∃k r,Reads x j p q m k r := by
  obtain ⟨k,u,e⟩ := factor (m+1) (by omega)
  exact ⟨k,_,read a h e⟩

theorem Levels.again (a : Levels x p q) (h : Seed x j) (k l : Nat) :
    ∃m r,l≤m ∧ Reads x j p q m k r := by
  have b := Nat.mul_le_mul_right (2*l+1) (show 1≤2^k from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at b
  let m := 2^k*(2*l+1)-1
  have e : m+1=2^k*(2*l+1) := by unfold m;omega
  exact ⟨m,_,by omega,read a h e⟩

theorem Reads.active (a : Reads x j p q m k r) (h : Seed x j) :
    Link x r.tick r.slot r.side ∧ Chain x j (Depth.slot r.slot) (Bridge.first r) :=
  ⟨launch h a.destination,Bridge.chain h a.destination⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
