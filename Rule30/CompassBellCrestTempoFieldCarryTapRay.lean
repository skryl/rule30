import Rule30.CompassBellCrestTempoFieldCarryTapReplay

/-! The first raw change reaches the east probe by left permutivity.
A second toggle is strictly behind the first front and cannot cancel it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


def travel (e : Bool) := if e then 743 else 747
def ray (e : Bool) : Int := if e then -8577 else -8581
def tick (k : Nat) (e : Bool) := period*k+8614+travel e
def differs (r v : Nat → Row) (t : Nat) :=
  (∀i<t,r i Choral.probe=v i Choral.probe) ∧ r t Choral.probe≠v t Choral.probe

variable {x y : Row} {p j : Int} {e f : Bool} {k i : Nat}

theorem single (x : Row) (j : Int) : Rightmost (Duo.mark x j true) x j := by
  constructor
  · simp [Duo.mark,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip]
  intro i hi
  rw [Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega)]

theorem retain (h : Rightmost x y p) (l : j<p) (f : Bool) :
    Rightmost (Duo.mark x j f) y p := by
  cases f
  · exact h
  refine ⟨?_,fun i e => ?_⟩
  · exact ((single x j).2 p l).symm ▸ h.1
  exact ((single x j).2 i (by omega)).trans (h.2 i e)

theorem front (h : e=true ∨ f=true) (x : Row) (a : Bool) :
    Rightmost (Carry.next x (-8696) a e f) (run x (delay a)) (ray e+↑(delay a)) := by
  rw [Carry.next,Carry.first]
  cases e
  · have q : f=true := h.resolve_left (by decide)
    subst f
    exact single (run x (delay a)) _
  exact retain (j:= -8696+115+↑(delay a)) ((single x (-8577)).after (delay a)) (by omega) _

theorem low (x : Row) (e : Bool) (h : i<743) :
    run (Carry.first x (-8696) e) i Choral.probe=run x i Choral.probe := by
  cases e
  · rfl
  exact ((single x (-8577)).after i).2 Choral.probe (by unfold Choral.probe;omega)

theorem after (x : Row) (k : Nat) (h : e=true ∨ f=true) {t : Nat}
    (l : delay (Recur.gate x k 0)≤t) :
    Rightmost (trace x k e f (period*k+8614+t)) (run x (period*k+8614+t))
      (ray e+↑t) := by
  rw [trace,if_neg (by omega),if_neg (by omega),run_add x (period*k+8614)]
  have g := (front h (run x (period*k+8614)) (Recur.gate x k 0)).after
    (t-delay (Recur.gate x k 0))
  rw [←run_add,Nat.add_sub_cancel' l,
    show ray e+↑(delay (Recur.gate x k 0))+↑(t-delay (Recur.gate x k 0):Nat)=ray e+↑t by omega] at g
  rwa [show period*k+8614+t-(period*k+8614+delay (Recur.gate x k 0))=
    t-delay (Recur.gate x k 0) by omega]

theorem edge (e : Bool) : ray e+↑(travel e)=Choral.probe ∧ 743≤travel e := by
  cases e <;> decide

theorem hit (x : Row) (k : Nat) (h : e=true ∨ f=true) :
    differs (trace x k e f) (run x) (tick k e) := by
  have d := Carry.date (Recur.gate x k 0)
  have q := edge e
  rw [tick]
  constructor
  · intro i l
    by_cases a : i<period*k+8614
    · rw [earlier _ _ a]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    by_cases b : t<delay (Recur.gate x k 0)
    · rw [trace,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
        low _ _ (by omega),←run_add]
    exact (after x k h (Nat.le_of_not_lt b)).2 Choral.probe (by omega)
  have p := (after x k h (t:=travel e) (by omega)).1
  rwa [q.1] at p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
