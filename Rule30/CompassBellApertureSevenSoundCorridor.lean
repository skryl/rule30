import Rule30.CompassBellApertureSevenSoundContact

/-! A common, initially healthy input to the local oscillator.
All earlier pulses have their pin high, even on a successful run. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def contact (m : Nat) := 1131+1677*m
def transfer (m : Nat) := 1013+1677*m

theorem farther {x : Row} {b : Int} {t : Nat} (h : Lower x b t) (i : Nat) :
    Lower x (b-41*↑i) (t+i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show b-41*↑(i+1:Nat)=b-41*↑i-41 by omega]
    exact ih.west

theorem gateStart {m : Nat} (n : Nat) (b : Bool) (a : 0<m) :
    Lower (masked n m b) 41 12 := by
  have h := farther (Canal.lower (Canal.site (13*m)) 0 (Canal.fuel [b])) (13*m-1)
  rw [show Canal.site (13*m)-41*↑(13*m-1:Nat)=41 by unfold Canal.site;omega] at h
  intro i
  rw [masked,trial,if_neg (by unfold valve;rw [offset];omega)]
  exact h.phase (by omega) i

private theorem baseline {x : Row} {t : Nat} (h : Lower x 41 12)
    (q : ∀ i<t,¬Canal.hit (run x i) 41) (u : t%13=0) : run x t 4=true := by
  have p : Lower (run x t) 41 (12+t) := by
    clear u
    induction t with
    | zero => exact h
    | succ t ih => exact (ih (fun i v => q i (by omega))).next (q t (by omega))
  rw [show (4:Int)=41-↑(37:Nat) by decide,p.phase (u:=12) (by omega)]
  decide +kernel

set_option maxRecDepth 1500 in
private theorem negative (m : Nat) : Canal.Off (sender m false) (Canal.site (13*m)) := by
  have r : Canal.inspect Canal.sleeps 273 0 (Canal.fuel [false])=true := by decide +kernel
  exact Canal.silent r _

theorem onTime {n m : Nat} {b : Bool} (a : 0<m) (q : ¬(b=true ∧ m≤n))
    (t : Nat) (u : t%13=0) : run (masked n m b) t 4=true := by
  apply baseline (gateStart n b a) _ u
  intro i _
  by_cases e : m≤n
  · have l : b=false := Bool.eq_false_iff.mpr (fun v => q ⟨v,e⟩)
    rw [l,openGate e]
    have z := negative m (13*m-1) i
    rwa [show Canal.site (13*m)-41*↑(13*m-1:Nat)=41 by unfold Canal.site;omega] at z
  have z := (closed (show n<m by omega) b).forever (13*n+5) i
  rwa [show post n-41*↑(13*n+5:Nat)=41 by rw [offset];omega] at z

theorem inFlight {m : Nat} (a : 0<m) :
    Canal.First (sender m true) 41 (transfer m) ∧
      Canal.Pulse (run (sender m true) (transfer m)) 41 := by
  have z := Canal.each (13*m) (13*m-1)
  rw [show Canal.site (13*m)-41*↑(13*m-1:Nat)=41 by unfold Canal.site;omega,
    show 1142+129*(13*m-1)=transfer m by unfold transfer;omega] at z
  exact z

theorem delivery {n m : Nat} (a : 0<m) (h : m≤n) :
    let s := masked n m true
    (∀ i<contact m,i%13=0 → run s i 4=true) ∧
    Lower (run s (contact m)) 0 0 ∧ run s (contact m) 4=false ∧
    Canal.Locked (trial (run s (contact m)) 4 true) 0 0 := by
  obtain ⟨g,v⟩ := inFlight a
  obtain ⟨z,p⟩ := lastPulse (b:=0) v
  have e := gateStart n true a
  rw [openGate h] at e
  dsimp only
  rw [openGate h,show contact m=transfer m+118 by unfold contact transfer;omega,run_add]
  refine ⟨?_,p⟩
  intro i l u
  by_cases w : i<transfer m
  · exact baseline e (fun j d => g.2 j (by omega)) u
  rw [show i=transfer m+(i-transfer m) by omega,run_add]
  exact z _ (by omega) (by unfold transfer at *;omega)

end Rule30.Watched.Control.Seven.Edge.Sound
