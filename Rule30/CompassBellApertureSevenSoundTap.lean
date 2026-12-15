import Rule30.CompassBellApertureSevenSoundRelay

/-!
The same generated tap is live for every deadline from tick 197 on.
Its diagnostic replacement suppresses the report at any separation,
including when the receiver is continuously open.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def radius : Option Nat → Nat
  | none => 0
  | some d => 41*(d+37)

theorem exterior (p : Option Nat) (m : Nat) (b : Bool) :
    Lower (wire p m b) (-↑(radius p)) 0 := by
  cases p with
  | none => rw [radius,Int.natCast_zero,Int.neg_zero];exact lower m b
  | some d =>
    intro i
    rw [wire,clip,gate,if_pos (by omega),radius,
      show (-(-↑(41*(d+37):Nat)-(i:Int))).toNat=41*(rail 0 d).length+i by rw [length];omega,
      Canal.Gap.fixed]

theorem right (p : Option Nat) (m : Nat) (b : Bool) : Eastern (sender m b) (wire p m b) := by
  cases p with
  | none => exact fun _ _ => rfl
  | some d => exact (gated (lower m b) d).east

variable {s u : Row} {a d : Nat}

theorem Ahead.tested (h : Ahead s u a d) {i : Int} (v : 0<i) (b : Bool) :
    Ahead (trial s i b) (trial u i b) a d := by
  refine ⟨?_,?_,?_⟩
  · intro j;rw [trial,if_neg (by omega),h.base]
  · intro j;rw [trial,if_neg (by omega),h.program]
  intro j l;rw [trial,trial,h.east _ l]

theorem positive (m : Nat) : 0<site m := by unfold site Canal.site;omega

theorem written (p : Option Nat) (m : Nat) :
    run (wire p m true) 196 (site m)=false := by
  rw [←(Canal.generated (13*m)).2.2.2]
  apply light_cone
  intro i l _
  exact (right p m true _ (by unfold site Canal.site at *;omega)).symm

theorem suppressed (p : Option Nat) (m : Nat) (l : Allows p 196) :
    ¬alarm.eventually (trial (run (wire p m true) 196) (site m) true) := by
  have n : ¬alarm.eventually (trial (run (sender m true) 196) (site m) true) := by
    have h := Canal.send (13*m) true
    rw [Canal.placed] at h
    exact fun f => Bool.false_ne_true (h.mp f).symm
  cases p with
  | none => exact n
  | some d =>
    have h := (gated (lower m true) d).walk (t:=196) (Nat.le_of_lt (l d rfl))
      (fun i a => before m true i (by unfold arrival;omega))
    exact (h.tested (positive m) true).closed (fun i _ a => n ⟨i,a⟩)

theorem pre (p : Option Nat) (m : Nat) (b : Bool) :
    Quiet (wire p m b) (arrival m) := by
  by_cases h : b=true ∧ Allows p (arrival m)
  · rw [h.1];exact (accept p m h.2).2
  exact fun i _ v => reject p m b h ⟨i,v⟩

theorem onward (p : Option Nat) (m : Nat) :
    alarm.eventually (run (wire p m true) 196) ↔ Allows p (arrival m) := by
  constructor
  · rintro ⟨t,g⟩
    exact ((resolved _ _ _).mp ⟨196+t,by rw [run_add];exact g⟩).2
  intro h
  exact ⟨arrival m-196,by
    rw [←run_add,Nat.add_sub_of_le (by unfold arrival;omega : 196≤arrival m)]
    exact (accept p m h).1⟩

end Rule30.Watched.Control.Seven.Edge.Sound
