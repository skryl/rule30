import Rule30.DoubleTapeQuadReport
import Rule30.DoubleTapeSealDelivery

/-! Run the whole finite list with no intervening guards and detect the final
state at a fixed site. The last projection takes 3330 ticks once per program. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

variable {p : Stream} {n i t : Nat} {q : State}

theorem patch (p : Stream) (n : Nat) (q : State) :
    Stream.Patch p (word p n q) q n := by
  have e (i k : Nat) : Pins (load p i k)
      (Stream.clock p (i+k)-Stream.clock p i) (Stream.build p i k) := by
    induction k generalizing i with
    | zero => intro j lo hi;simp at lo;omega
    | succ k ih =>
      rw [load,Stream.build]
      have d := (p i).preserve (ih (i+1))
      have u := Stream.later p (i+1) k
      rw [Stream.clock,show i+1+k=i+(k+1) by omega] at u d
      exact fun j lo hi => d j (by omega) hi
  refine ⟨?_,fun j l _ => if_neg (by omega)⟩
  intro j lo hi
  rw [word,if_pos hi,lower,Nat.sub_zero]
  exact e 0 n _ (by rw [Nat.zero_add,Stream.clock];omega) (by omega)

def phase (p : Stream) (n : Nat) (q : State) (i : Nat) :=
  run (word p n q) (Stream.clock p i)

theorem prepared (le : i≤n) (p : Stream) (q : State) :
    Down (phase p n q i) (lower p n i) ∧ Mode (phase p n q i) (Stream.state p q i) := by
  induction i with
  | zero => exact ⟨down _ _ _,here _ _ _⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [lower_next (by omega : i<n)] at a
    rw [phase,Stream.clock,run_add,Stream.state]
    exact (Loop.send (p:=p i) a b).2

theorem opening (le : i≤n) (p : Stream) (q : State) :
    ∃ v : Loop, ∃ y, Down (phase p n q i) (v.make y) := by
  have a := (prepared le p q).1
  rcases Nat.eq_or_lt_of_le le with z|lt
  · subst i
    rw [lower,Nat.sub_self,load] at a
    exact ⟨_,_,a⟩
  rw [lower_next lt] at a
  exact ⟨_,_,a⟩

theorem boundary (h : fits p n) (q : State) {t : Nat}
    (a : alarm.fires (run (word p n q) t)) : Stream.clock p n≤t := by
  apply Seal.bound checked.2 (Stream.clock p) rfl _ _ a
  · intro j l
    rw [Stream.clock]
    exact Nat.add_le_add_left (h j l) _
  intro j l
  obtain ⟨v,y,d⟩ := opening l p q
  exact Seal.fixed d exit_safe checked.1 rfl

theorem exact_time (h : fits p n) (q : State) (t : Nat) :
    alarm.fires (run (word p n q) t) ↔ t=time p n ∧ Stream.state p q n=0 := by
  by_cases l : Stream.clock p n≤t
  · obtain ⟨a,b⟩ := prepared (Nat.le_refl n) p q
    have e := final a b (t-Stream.clock p n)
    rw [phase,←run_add,Nat.add_sub_of_le l] at e
    exact e.trans (and_congr_left' (by unfold time;omega))
  exact ⟨fun a => False.elim (l (boundary h q a)),fun a => False.elim
    (l (by rw [a.1];unfold time;omega))⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
