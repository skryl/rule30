import Rule30.CompassBellCrestTempoFieldCarryDuetSource

/-! Edit either real contact of the comparison. It toggles just that alarm,
changes every later selector, and leaves the later real contact pairs active. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def edited (u v : Menu) (i : Nat) (e f : Bool) :=
  Tap.trace (install u v) (index i) e f

variable {u v : Menu} {k i t : Nat} {e f : Bool}

theorem change (u v : Menu) (i : Nat) (e f : Bool) :
    Tap.Changes (wire u v) (wire u (Echo.change v i e f)) (index i) e f := by
  constructor
  · rw [right,right,Echo.change,if_pos rfl]
  intro j l
  rw [wire,wire]
  split
  · rfl
  split
  · rfl
  rw [Echo.change,if_neg (by unfold index at l;omega)]

theorem editedTrack (u v : Menu) (i : Nat) (e f : Bool) :
    Track (edited u v i e f) (wire u v) (wire u (Echo.change v i e f)) :=
  trial (change _ _ _ _ _)

theorem alarms (u v : Menu) (i t : Nat) (e f : Bool) :
    alarm (edited u v i e f) t ↔ ∃j,t=stamp j ∧ u j≠Echo.change v i e f j := by
  simp only [hits (editedTrack _ _ _ _ _) (formed _ _) (formed _ _) t,left,right]

theorem toggle (u v : Menu) (i t : Nat) (e f : Bool) :
    (¬(alarm (edited u v i e f) t ↔ alarm (run (install u v)) t)) ↔
      t=stamp i ∧ e≠f := by
  rw [alarms,stream]
  by_cases p : t=stamp i
  · subst t
    have d (j : Nat) : stamp i=stamp j ↔ j=i := by unfold stamp pulse period index;omega
    simp only [d,exists_eq_left,Echo.change,if_pos rfl,true_and]
    cases u i <;> cases v i <;> cases e <;> cases f <;> decide
  have q : (∃j,t=stamp j ∧ u j≠Echo.change v i e f j) ↔ ∃j,t=stamp j ∧ u j≠v j := by
    apply exists_congr
    intro j
    by_cases l : j=i
    · subst j
      simp [p]
    rw [Echo.change,if_neg l]
  simp [p,q]

theorem later (u v : Menu) (i : Nat) (e f : Bool) (l : index i<k) :
    let a := Recur.state (wire u (Echo.change v i e f)) false k
    let b := wire u v k
    let x := edited u v i e f
    x (period*k) 0=a ∧ Contacts (x (period*k+8614)) (-8614) a b ∧
      (a≠Recur.gate (install u v) k 0 ↔ e≠f) := by
  have c := change u v i e f
  obtain ⟨h,p⟩ := Choral.activated (wire u v) false
  have d := Tap.renewed h e f l
  rw [p,c.after _ l] at d
  refine ⟨(c.returned l false).2,d,?_⟩
  dsimp only [install]
  rw [(h.live _).2,p,←c.after _ l]
  cases Recur.state (wire u v) false k <;> cases e <;> cases f <;> decide

theorem control (h : start u v i) (e f : Bool) :
    let k := index i+1
    let s := ! (e^^f)
    let x := edited u v i e f
    x (period*k) 0=s ∧ Contacts (x (period*k+8614)) (-8614) s true ∧
      delay s=(if e=f then 1 else 3) := by
  obtain ⟨a,b,_⟩ := later u v i e f (k:=index i+1) (by omega)
  have q := (controller h).1
  rw [install,((Choral.activated _ _).1.live _).2,(Choral.activated _ _).2] at q
  have p : Recur.state (wire u (Echo.change v i e f)) false (index i+1)=(!(e^^f)) := by
    rw [←(change _ _ _ _ _).after _ (by omega),q]
    cases e <;> cases f <;> rfl
  rw [p] at a b
  have g : wire u v (index i+1)=true := by
    rw [show index i+1=6*(i+1) by unfold index;omega]
    exact (formed _ _ _).1
  rw [g] at b
  exact ⟨a,b,by cases e <;> cases f <;> decide⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
