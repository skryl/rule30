import Rule30.TrackChimeFrostFlightOnlineTimer

/-! The observer starts at the first launch and knows only the
finite rule table. The next command never precedes the observations
used for the decision, including on the first nonempty write. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line cursor)

inductive State (p : CTS.Program) (x : Row) : Nat → Mark → Nat → Prop
  | initial : State p x 0 none 0
  | step {i q n b c s r d y m} :
      State p x i q n → Triple x q n b c s r → compare s r=some d →
      select x q n (Snap.pack (Snap.app p (cursor p i) (some d))) y →
      firstPass x y s m → c≤m → State p x (i+1) (revised s r) m

def Report (p : CTS.Program) (x : Row) (c : Nat) :=
  ∃i q n b s,State p x i q n ∧ Triple x q n b c s s

variable (p : CTS.Program) (w : Word)

def start (i : Nat) := tick p w i 0
def chosen (i : Nat) := tick p w i (Snap.pack (send p w i))

theorem atStart (i : Nat) : At w i (line p w i) (start p w i) := by
  have z := restoredAge p w i 0
  rw [due,Nat.zero_mul,Nat.add_zero] at z
  exact z

theorem choice (i y : Nat) :
    select (seed w) (marker i) (start p w i) (Snap.pack (send p w i)) y ↔ y=chosen p w i := by
  rw [classify (atStart p w i)]
  have a := restoredAge p w i 0
  have b := restoredAge p w i (Snap.pack (send p w i))
  rw [due,Nat.zero_mul] at a
  rw [due] at b
  change y=tick p w i 0+Snap.pack _*spacing p w i ↔ _
  unfold chosen
  omega

theorem sequence (i : Nat) (l : line p w i≠[]) :
    start p w i+unitAt i+unitAt i≤start p w (i+1) := by
  have a := restoredAge p w i 0
  have b := restoredAge p w (i+1) 0
  rw [due,Nat.zero_mul] at a
  rw [due,Nat.zero_mul,Flight.step _ _ _ l] at b
  have d : unitAt i+unitAt i≤2^order p w i := by
    obtain ⟨e,v,h⟩ := List.exists_cons_of_ne_nil l
    rw [order,h]
    exact before _ _ _
  unfold start
  omega

def Good (i : Nat) := State p (seed w) i (marker i) (start p w i)

theorem initial : Good p w 0 := by rw [Good,start,immediate,marker];exact .initial

theorem advance (i : Nat) (a : Good p w i) (l : line p w i≠[]) : Good p w (i+1) := by
  obtain ⟨b,c,s,r,h⟩ := meet _ _ _ _ (atStart p w i)
  have u := decision (atStart p w i) h
  have g := update (atStart p w i) h l
  have y := first (atStart p w i) h.first
  have t : s=site p w i := y
  have q := gap _ _ _ _ (atStart p w i) h
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil l
  have j : (line p w i).head?=some d := by rw [e];rfl
  rw [Good,←g]
  refine .step (y:=chosen p w i) a h (u.trans j) ?_ ?_ (by have := sequence _ _ _ l;omega)
  · rw [←j]
    exact (choice p w i (chosen p w i)).mpr rfl
  rw [t]
  exact (regenerate p w i l).1

theorem sound (i : Nat) (q : Mark) (n : Nat) (g : State p (seed w) i q n) :
    q=marker i ∧ n=start p w i := by
  induction g with
  | initial => rw [start,immediate,marker];exact ⟨rfl,rfl⟩
  | @step i q n b c s r d y m _ h f j u _ ih =>
    rcases ih with ⟨rfl,rfl⟩
    have v := decision (atStart p w i) h
    have e := f.symm.trans v
    have l : line p w i≠[] := by intro a;rw [a] at e;contradiction
    rw [e] at j
    have t : s=site p w i := first (atStart p w i) h.first
    rw [t,(choice p w i _).mp j] at u
    exact ⟨update (atStart p w i) h l,uniquePass u (regenerate _ _ _ l).1⟩

end Rule30.TrackChime.Frost.Flight.Online
