import Rule30.DoubleTapeStationAlarm

/-! Distinguish the two halves of a clock cycle at the same sites.
The alternate opcode also toggles the state, but its site −19 is
low. The original detector therefore fires indefinitely on one
branch and never on the other, without a sampling clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Phase
open Ruler Receiver.Wave.Dispatch Routing.Op
set_option Elab.async false

def alternate (y : Row) : Row := fun j =>
  if j< -17 then base y j else layout true true (j-5)
def pair (y : Row) := make true (alternate y)
def finite : Nat → Row
  | 0 => fun _ => false
  | n+1 => pair (finite n)
def wire : Row := fun j => finite ((-j).toNat/606+1) j
def plan (b : Bool) := if b then alternate wire else wire
def Active (x : Row) (b q : Bool) :=
  Down x (plan b) ∧ ∃ a, Signal x a q

variable {x y : Row} {b q : Bool} {n m k t : Nat}

theorem alternate.pins (h : Pins x n y) :
    Pins (alternate x) (303+n) (alternate y) := by
  intro i lo hi
  rw [alternate,alternate]
  split
  · exact Loop.load.pins _ _ _ (by decide : 303≤2*303) h i lo hi
  rfl

theorem alternate.feed (h : Down x (alternate y)) : Feed x true true := by
  intro i lo hi
  have e := h (i+5) (by omega)
  rw [shift,show i+5+ -5=i by omega,alternate] at e
  split at e
  · rw [e,base.stock _ _ (by omega) (by omega),layout,if_pos (by omega),
      show i+5-5=i by omega]
  rwa [show i+5-5=i by omega] at e

theorem pair.pins (h : Pins x n y) : Pins (pair x) (606+n) (pair y) := by
  rw [show 606+n=303+(303+n) by omega]
  exact make.pins true (alternate.pins h)

theorem finite.agree (a : k≤n) (b : k≤m) :
    Pins (finite n) (606*k) (finite m) := by
  induction k generalizing n m with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [finite,finite,Nat.mul_succ,Nat.add_comm (606*k) 606]
        exact pair.pins (ih (by omega : k≤n) (by omega : k≤m))

theorem wire.prefix (n : Nat) : Pins wire (606*n) (finite n) := by
  intro i lo hi
  by_cases le : n≤(-i).toNat/606+1
  · exact finite.agree le (Nat.le_refl _) i lo hi
  exact finite.agree (Nat.le_refl _) (Nat.le_of_not_ge le) i (by omega) hi

theorem wire.supply : LeftEq wire (pair wire) := by
  intro i hi
  let n := (-i).toNat/606+1
  have lo : -↑(606*n:Nat)≤i := by unfold n;omega
  have e := wire.prefix (n+1) i (by omega) hi
  rw [finite] at e
  exact e.trans (pair.pins (wire.prefix n) i (by omega) hi).symm

theorem Active.feed (h : Active x b q) : Feed x b true := by
  cases b
  · exact Down.drive (LeftEq.trans h.1 wire.supply)
  exact alternate.feed h.1

theorem Active.next (h : Active x b q) : Active (run x 303) (!b) (!q) := by
  obtain ⟨a,g⟩ := h.2
  have f : Arrival x (!q) := by simpa [result] using h.feed.arrive g
  refine ⟨f.lower ?_,false,f.next⟩
  intro i hi
  cases b
  · have e := LeftEq.trans h.1 wire.supply
    rw [e _ (by omega),pair,make,if_pos (by omega)]
    rfl
  rw [h.1 _ (by omega),plan,if_pos rfl,alternate,if_pos (by omega)]
  rfl

theorem Active.cycle (h : Active x b q) : Active (run x 606) b q := by
  have r := h.next.next
  rwa [←run_add,Bool.not_not,Bool.not_not] at r

theorem Active.advance (h : Active x b q) (k : Nat) : Active (run x (606*k)) b q := by
  induction k with
  | zero => rw [Nat.mul_zero,run];exact h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.cycle

theorem Active.read (h : Active x b q) :
    x (-19)=(!b) ∧ x (-2)=q ∧ x (-1)=true := by
  obtain ⟨_,g⟩ := h.2
  refine ⟨?_,g.read⟩
  rw [h.feed _ (by decide) (by decide)]
  cases b <;> decide

theorem Active.stamp (h : Active x b q) :
    alarm.fires x ↔ b=false ∧ q=false := by
  rw [alarm.hit]
  constructor
  · rintro ⟨d,f⟩
    have e : x (-19)=true := (d _ (by decide) (by decide)).trans (by decide)
    exact ⟨by simpa using h.read.1.symm.trans e,h.read.2.1.symm.trans f.read.1⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨a,f⟩ := h.2
  refine ⟨h.feed,?_⟩
  cases a <;> exact f

theorem Active.quiet (h : Active x b q) (pos : 0<t) (lt : t<303) :
    ¬alarm.fires (run x t) := by
  intro a
  obtain ⟨d,f⟩ := alarm.hit.mp a
  by_cases early : t≤151
  · obtain ⟨_,g⟩ := h.2
    exact Bool.false_ne_true (h.feed.separate g pos early d).1.symm
  have v := h.next.feed
  rw [show 303=t+(303-t) by omega,run_add] at v
  exact Bool.false_ne_true (d.separate f (by omega) (by omega) v).1.symm

theorem Active.detect (h : Active x false q) (t : Nat) :
    alarm.fires (run x t) ↔ q=false ∧ ∃ k, t=606*k := by
  constructor
  · intro a
    have e := h.advance (t/606)
    by_cases z : t%606=0
    · have eq : t=606*(t/606) := by omega
      exact ⟨(e.stamp.mp (by rwa [←eq])).2,t/606,eq⟩
    apply False.elim
    by_cases first : t%606<303
    · apply e.quiet (t:=t%606) (by omega) first
      rwa [←run_add,show 606*(t/606)+t%606=t by omega]
    by_cases mid : t%606=303
    · have hit := e.next.stamp.mp (by rwa [←run_add,show 606*(t/606)+303=t by omega])
      exact Bool.false_ne_true hit.1.symm
    apply e.next.quiet (t:=t%606-303) (by omega) (by omega)
    rwa [←run_add,←run_add,show 606*(t/606)+(303+(t%606-303))=t by omega]
  rintro ⟨e,k,rfl⟩
  exact (h.advance k).stamp.mpr ⟨rfl,e⟩

theorem Active.periodic (h : Active x b q) : Pulse.eventuallyRepeats x := by
  apply Pulse.half_period 606 0 606 (-611) (by decide)
  intro j lo
  have a := h.cycle.1 (j+611) (by omega)
  have v := h.1 (j+611) (by omega)
  rw [shift,show j+611+ -5=j+606 by omega] at a
  rw [shift,show j+611+ -5=j+↑(606:Nat) by omega] at v
  rw [Ruler.origin,frame]
  exact a.trans v.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Phase
