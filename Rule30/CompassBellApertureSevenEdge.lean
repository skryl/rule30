import Rule30.CompassBellApertureSevenTrial

/-!
With the seven-phase wall to the left, the last tick of every
cycle reads a generated request and a generated veto. The first
successful pair gives the first stationary report one tick later.
-/
namespace Rule30.Watched.Control.Seven.Edge

def wants (y : Row) := !y 1
def blocks (y : Row) := y 2
def permit (d : Nat) (y : Row) := decide (d%7=6) && wants y && !blocks y

structure Live (d : Nat) (y : Row) : Prop where
  stable : ∀ i : Int,i≤0 → y i=wall d i
  quiet : ¬alarm.fires y

variable {d : Nat} {y : Row}

theorem centerBit (h : Live d y) : y 0=clock d := by
  rw [h.stable 0 (by decide),←left d 0 (by decide : (0:Int)≤0),center]

theorem restores (h : Live d y) (i : Int) (l : i≤0) :
    step y i=wall (d+1) i := by
  rw [step,h.stable i l,h.stable _ (by omega),←behind]
  by_cases e : i=0
  · subst i
    by_cases b : d%7=0
    · have z : y 1=false := by
        apply Bool.eq_false_iff.mpr
        intro u
        apply h.quiet
        rw [alarm_iff,centerBit h,clock,b,u]
        exact ⟨rfl,rfl⟩
      rw [show (0:Int)+1=1 by decide,z,show wall d 1=false by rw [wall,b];rfl]
    have a := centerBit h
    rw [h.stable _ (by decide),clock,decide_eq_true b] at a
    simp [a,localRule]
  rw [h.stable _ (by omega)]

theorem nextAlarm (h : Live d y) : alarm.fires (step y) ↔ permit d y=true := by
  rw [alarm_iff,restores h 0 (by decide),←left (d+1) 0 (by decide : (0:Int)≤0),
    center,clock,step,show (1:Int)-1=0 by decide,centerBit h,clock,permit,wants,blocks]
  by_cases e : d%7=6
  · rw [decide_eq_true e,decide_eq_false (by omega : ¬(d+1)%7≠0),
      decide_eq_true (by omega : d%7≠0)]
    change false=false ∧ localRule true (y 1) (y 2)=true ↔ _
    cases a : y 1 <;> cases b : y 2 <;> decide
  rw [decide_eq_false e,decide_eq_true (by omega : (d+1)%7≠0)]
  simp

theorem Live.next (h : Live d y) (q : permit d y=false) : Live (d+1) (step y) :=
  ⟨restores h,fun g => Bool.noConfusion (q.symm.trans ((nextAlarm h).mp g))⟩

theorem survives (h : Live 0 y) (d : Nat) (p : ∀ i<d, permit i (run y i)=false) :
    Live d (run y d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact (ih (fun i l => p i (by omega))).next (p d (by omega))

theorem first (h : Live 0 y) (p : ∀ i<d, permit i (run y i)=false)
    (a : permit d (run y d)=true) : First y (d+1) := by
  exact ⟨(nextAlarm (survives h _ p)).mpr a, fun i l =>
    (survives h i (fun j z => p j (by omega))).quiet⟩

theorem ether (d : Nat) : run (wall 0) d=wall d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih];funext i;exact behind d i

theorem silent : ¬alarm.eventually (wall 0) := by
  rintro ⟨d,h⟩
  rw [ether,alarm_iff,←left d 0 (by decide : (0:Int)≤0),center,clock] at h
  have t : d%7=0 := by simpa using h.1
  have u := h.2
  rw [wall,t] at u
  contradiction

theorem active (j : Nat) :
    let y := run (wall 0) (7*j+6)
    wants y=true ∧ blocks y=true := by
  dsimp only
  rw [ether,wants,blocks,wall,wall,show (7*j+6)%7=6 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.Watched.Control.Seven.Edge
