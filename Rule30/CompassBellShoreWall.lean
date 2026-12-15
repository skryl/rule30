import Rule30.CompassBellBridgeLaunch
import Rule30.Carrier

/-!
A common medium for a right-going Bell gate and a left-going report.
The right-going frame shifts the pattern by 106 cells per tick.
The left-going frame shifts it by 104. Thus each following western
line that stays zero can transmit a bit for an arbitrary distance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Ruler (frame)
open Carrier (ray)

def pattern : Nat :=
  0xc91c7dca61a2e02eb3a227a4d62db9e44360574ff4d08f7656c60c5396ef17ea6

def wall (i : Int) : Bool := pattern.testBit (i%260).toNat

theorem repeat_at {i j : Int} (e : i%260=j%260) : wall i=wall j := by
  rw [wall,wall,e]

private theorem table (k : Fin 260) :
    step wall k.val=wall (↑k.val+105) := by decide +revert +kernel

theorem shift (i : Int) : step wall i=wall (i+105) := by
  let k : Fin 260 := ⟨(i%260).toNat,by omega⟩
  have e : (k.val:Int)=i%260 := by dsimp [k];omega
  rw [step,repeat_at (i:=i-1) (j:=↑k.val-1) (by omega),
    repeat_at (i:=i) (j:=↑k.val) (by omega),
    repeat_at (i:=i+1) (j:=↑k.val+1) (by omega),←step,table]
  exact repeat_at (by omega)

theorem lab (t : Nat) (i : Int) : run wall t i=wall (i+105*↑t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    rw [run,step,ih,ih,ih,
      show i-1+105*↑t=i+105*↑t-1 by omega,show i+1+105*↑t=i+105*↑t+1 by omega,
      ←step,shift]
    congr 1;omega

theorem east (t : Nat) (i : Int) : frame wall t i=wall (i+106*↑t) := by
  rw [frame,lab]
  congr 1;omega

theorem west (t : Nat) (i : Int) : ray wall t i=wall (i+104*↑t) := by
  rw [ray,lab]
  congr 1;omega

theorem protected_line (i : Int) (v : i%52=0 ∨ i%52=19) (t : Nat) :
    ray wall t i=false := by
  rw [west]
  let r := ((i+104*↑t)%260).toNat
  have e : (r:Int)=(i+104*↑t)%260 := by dsimp [r];omega
  rw [repeat_at (i:=i+104*↑t) (j:=r) (by omega)]
  have a : ∀ u : Fin 260, u.val%52=0 ∨ u.val%52=19 → wall u.val=false := by
    decide +kernel
  exact a ⟨r,by omega⟩ (by dsimp;omega)

def age (s : Nat) := 160*s

/-- Address on the initial line of the third gate input. -/
def port (s : Nat) := 228+2*age s

/-- Time at which that left-going line reaches ordinary site two. -/
def due (s : Nat) := 226+2*age s

def legal (s : Nat) := s%13=0 ∨ s%13=1 ∨ s%13=7 ∨ s%13=10 ∨ s%13=11

theorem phase (s t : Nat) (i : Int) :
    ray wall t (↑(port s)+i)=wall (228+320*(↑(s%13):Int)+i+104*↑(t%5)) := by
  rw [west]
  apply repeat_at
  unfold port age
  omega

theorem at_port (s : Nat) (i : Int) :
    wall (↑(port s)+i)=wall (228+320*(↑(s%13):Int)+i) := by
  apply repeat_at
  unfold port age
  omega

variable {s : Nat}

theorem quiet (a : 13 ∣ s) (t : Nat) : ray wall t (↑(port s)-1)=false := by
  apply protected_line
  right
  unfold port age
  omega

theorem low (a : 13 ∣ s) : wall (port s)=false := by
  have w := at_port s 0
  rw [Nat.mod_eq_zero_of_dvd a,Int.add_zero] at w
  exact w.trans (by decide +kernel)

theorem erased (h : legal s) (a : ¬13 ∣ s) :
    ray wall 0 (↑(port s)-1)=true ∨ ray wall 1 (↑(port s)-1)=true := by
  rw [show (↑(port s):Int)-1=↑(port s)+(-1) by omega,phase,phase]
  rcases h with h|h|h|h|h
  · exact False.elim (a (Nat.dvd_of_mod_eq_zero h))
  all_goals rw [h]; decide +kernel

theorem reference (h : legal s) {t : Nat} (e : t%5=1) :
    ray wall t (port s)=decide (13 ∣ s) := by
  have a := phase s t 0
  rw [Int.add_zero,e] at a
  rw [a,show decide (13 ∣ s)=decide (s%13=0) by simp [Nat.dvd_iff_mod_eq_zero]]
  rcases h with h|h|h|h|h <;> rw [h] <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
