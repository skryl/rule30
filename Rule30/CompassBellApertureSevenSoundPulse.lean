import Rule30.CompassBellApertureSevenSoundGate

/-!
The unaided thirteen-tick medium enforces a blank query at the start
of each quiet cycle. If its second eastern cell were high, the pair
would already fire at tick three.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def Quiet (s : Row) (t : Nat) := ∀ i<t,¬alarm.fires (run s i)
def Probe (s : Row) := s 0=false ∧ s 1=false ∧ s 2=false

variable {t d : Nat} {s : Row}

theorem Quiet.lower (q : Quiet s t) (h : Lower s 0 0) : Lower (run s t) 0 t := by
  induction t with
  | zero => exact h
  | succ t ih => exact (ih (fun i l => q i (by omega))).next (mt (Canal.atZero _).mpr (q _ (by omega)))

private theorem bound {p : Row} (x : p 0=false) (w : p 1=false) (a : step p 0=true)
    (b : step (step p) 0=true) (y : p 2=true) : step (step (step p)) 1=true := by
  have h : step p 1=true := by rw [step,show (1:Int)-1=0 by rfl,x,show (1:Int)+1=2 by rfl,y];simp [localRule]
  have g : step (step p) 1=false := by rw [step,show (1:Int)-1=0 by rfl,a,h];rfl
  have u : step p 2=true := by
    rw [step,y,show (2:Int)-1=1 by rfl,w]
    change localRule false true _=_
    simp [localRule]
  have j : step (step p) 2=false := by rw [step,show (2:Int)-1=1 by rfl,h,u];rfl
  rw [step,show (1:Int)-1=0 by rfl,b,g,show (1:Int)+1=2 by rfl,j]
  rfl

theorem blank (h : Lower s 0 0) (q : Quiet s (t+4)) (e : t%13=0) : Probe (run s t) := by
  have p (j : Nat) (l : j≤3) : run s (t+j) 0=Canal.clock j := by
    have a : Quiet s (t+j) := fun i r => q i (by omega)
    exact ((a.lower h).phase (u:=j) (by omega)).current
  have a : run s t 0=false := p 0 (by decide)
  have b : run s t 1=false := Bool.eq_false_iff.mpr (fun v =>
    q t (by omega) ((alarm_iff _).mpr ⟨a,v⟩))
  refine ⟨a,b,Bool.eq_false_iff.mpr (fun c => q (t+3) (by omega) ((alarm_iff _).mpr
    ⟨p 3 (by decide),?_⟩))⟩
  exact bound a b (p 1 (by decide)) (p 2 (by decide)) c

end Rule30.Watched.Control.Seven.Edge.Sound
