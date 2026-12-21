import Rule30.GridRevisitMajorityHigherShiftStoreRoute

/-!
An oscillator launcher with arbitrary incoming stock can write a
chosen protected bit. The launcher, the scanned word, and an optional
script supply the target bit. Independent lower register values
can toggle that answer by the AND of any two lower addresses.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit
open Transit.Wake (site)
open Arithmetic (Tape)
open Word (Route)
open LampStop.Borrow.Script (Job ticks code value)
set_option maxHeartbeats 1400000
set_option Elab.async false

abbrev Device := RingScan.Tape → Int → Row

def Offers (F : Device) (t : Nat) (b : Bool) :=
  ∀ (p : Int) (r : Nat) (w : List Bool) (f : Diagonal.Tape),
    Route (run (F (Word.image r w f) p) t) p b r w f
def launch (F : Device) (t r : Nat) (w : List Bool) (q : List Job) (i m : Nat) (v : Tape) :=
  F (image t r w q i m v) (origin t i)
def board (F : Device) (t r : Nat) (w : List Bool) (q : List Job) (i m : Nat) (v : Tape) :=
  row (launch F t r w q i m v) (release t r w q) i m
def finish (t r : Nat) (w : List Bool) (q : List Job) (i m : Nat) :=
  date (release t r w q) i m

variable {F : Device} {t a c : Nat} {b : Bool}

theorem Offers.wired (h : Offers F t b) (r : Nat) (w : List Bool)
    (q : List Job) (i m : Nat) (v : Tape) :
    Wired (launch F t r w q i m v) t b r w q i m v := h _ _ _ _

theorem Offers.serve (h : Offers F t b) (r : Nat) (w : List Bool)
    (q : List Job) (i m : Nat) (v : Tape) :
    Serving (launch F t r w q i m v) (release t r w q) i m v (answer b w q) :=
  (h.wired r w q i m v).serve

theorem Offers.west (h : Offers F t b) (r : Nat) (w : List Bool)
    (q : List Job) (i m : Nat) (v : Tape) {j : Int} (l : j≤0) :
    board F t r w q i m v j=Carrier.background j :=
  (h.serve r w q i m v).west (by unfold slide;omega)

theorem Offers.station (h : Offers F t b) (r : Nat) (w : List Bool)
    (q : List Job) (i m : Nat) (v : Tape) :
    let x := board F t r w q i m v
    let s := finish t r w q i m
    let d := answer b w q
    Station (run x s) d ∧ (∀k<i,run x s (site k-site i)=v k) ∧
      run x (s+4) (-4)=(d ^^ toggle (release t r w q) i m v) := by
  have e := h.serve r w q i m v
  exact ⟨e.station,fun _ l=>e.lower l,e.toggle⟩

def polarity (z : Bool) : Job := .op 6 z

theorem corrected (b z : Bool) (q : List Job) :
    value b (q++[polarity z])=(value b q ^^ z) := by
  rw [LampStop.Borrow.Script.value_append]
  cases value b q <;> cases z <;> rfl

theorem timetable (t r : Nat) (w : List Bool) (q : List Job) (z : Bool) :
    release t r w (q++[polarity z])=release t r w q+7 := by
  rw [release,release,LampStop.Borrow.Script.ticks_append,show ticks [polarity z]=7 by rfl]
  omega

theorem program (t r : Nat) (w : List Bool) (q : List Job) (i m : Nat)
    (l : a<c) (g : c<i) :
    ∃aux : Tape,∃s d z : Bool,∀(F : Device) (b u y : Bool), Offers F t b →
      let v := Lag.branch aux a c (u ^^ s) (y ^^ d)
      let x := board F t r w (q++[polarity z]) i m v
      let T := date (release t r w q+7) i m
      run x T (site a-site i)=(u ^^ s) ∧ run x T (site c-site i)=(y ^^ d) ∧
        run x T 0=(answer b w q ^^ z) ∧ run x (T+4) (-4)=(answer b w q ^^ (u && y)) := by
  obtain ⟨aux,s,d,z,h⟩ := gate (release t r w q+7) i m l g
  refine ⟨aux,s,d,z,fun F b u y f=>?_⟩
  have e := f.serve r w (q++[polarity z]) i m (Lag.branch aux a c (u ^^ s) (y ^^ d))
  rw [answer,corrected,timetable] at e
  dsimp only [board]
  rw [timetable]
  exact h _ _ _ _ e

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
