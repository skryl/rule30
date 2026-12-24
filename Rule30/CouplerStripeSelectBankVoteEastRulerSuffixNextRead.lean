import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixFlip
import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixSlice

/-! The first higher selection responds to the entire
remaining word. It is the first mismatch in the actual timing
code produced by the selected chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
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
open Block (Base Setup Phase Operation period atBlock Tracks)

structure Step (x : Row) (j : Nat) (p : Point) (q : Nat → Point)
    (k t d : Nat) (z : Point) : Prop where
  current : Reads x j p q (turn k t) k (send (q k) t)
  reply : Reads x j p q (later k t) (lift k d) z
  date : z.tick=(send (q k) t).tick+(q k).tick
  first : ∀m b r,turn k t<m → m<later k t → Reads x j p q m b r → b<k
  farther : Bridge.marker z<Bridge.marker (q k)
  tested : Disagrees (control x j q k) t d
  values : Disagrees (signal x j q k) t d
  copy : ∀i : Nat,i≤d →
    right x z.tick (Bridge.marker (q (lift k i)))=
      (control x j q k t i ^^ reference (control x j q k) i)
  active : Bridge.output x j z 0=right x (z.tick+1) (Depth.slot z.slot)
  chain : Chain x j (Depth.slot z.slot) (Bridge.first z)

variable {x : Row} {j k t d u : Nat} {p z : Point} {q : Nat → Point}

theorem step (a : Levels x p q) (h : Seed x j) (k : Nat) (e : t+1=2^d*(2*u+1)) :
    Step x j p q k t d (send (q (lift k d)) u) := by
  have c := atTurn a h k t
  have r := read a h (deeper k e)
  have v := (codes a h k).1.changes.compare e
  have b := (codes a h k).2.changes.compare e
  refine ⟨c,r,?_,fun _ _ _ l g f => between a h f l g,?_,b,v,?_,r.write h,(r.active h).2⟩
  · rw [r.time,c.time,a.times k,arrival,arrival,later,pulse]
    rw [show turn k t+2^k+1=turn k t+1+2^k by omega,Nat.mul_add]
  · rw [r.marker]
    exact a.far h (show k<lift k d by unfold lift;omega)
  intro i l
  have y := r.raw h a (show lift k i≤lift k d by unfold lift;omega)
  rw [y,b.copy l]
  simp [lift]

theorem reading (a : Levels x p q) (h : Seed x j) (k t : Nat) :
    ∃d z,Step x j p q k t d z := by
  obtain ⟨d,u,e⟩ := factor (t+1) (by omega)
  exact ⟨d,_,step a h k e⟩

theorem returns (a : Levels x p q) (h : Seed x j) (k d l : Nat) :
    ∃t z,l≤t ∧ Step x j p q k t d z := by
  have f := Nat.mul_le_mul_right (2*l+1) (show 1≤2^d from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at f
  let t := 2^d*(2*l+1)-1
  have y : t+1=2^d*(2*l+1) := by unfold t;omega
  exact ⟨t,_,by omega,step a h k y⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
