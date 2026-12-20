import Rule30.TrackSpoolRelay
import Rule30.TrackSpoolTape

/-! Read-only periodic material east of every active cone. Each padding
bit and every bit of the repeated 01 suffix uses a separate physical
site. The suffix is scheduled periodic material, not independently
stored information. -/
namespace Rule30.TrackSpool.Window
open Frame
set_option Elab.async false

def phase (y : Bool) : Int := if y then 4 else 0
def value (y : Bool) (i : Int) := decide ((phase y-i)%5<3)
def Stock (x : Row) (j : Int) (y : Bool) :=
  ∀ i : Int,299≤i → x (j+i)=value y i

theorem downstream {x y : Row} {s : Int} (h : ∀ i,s<i → x i=y i)
    (t : Nat) (i : Int) (far : s+t<i) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem untouched {z j : Int} {u : Frame} {y : Bool} {t : Nat}
    (far : z+2+↑t<j+299) (p : (z+3*t-j)%5=phase y) :
    Stock (run (start z u) t) j y := by
  have h : ∀ i : Int,z+2<i → start z u i=Pulse.base z i := by
    intro i l
    rw [start,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [downstream h _ _ (by omega),Pulse.travel,Pulse.base,value,←p]
  apply decide_eq_decide.mpr
  omega

theorem beforeStock (z : Int) (u : Frame) :
    Stock (before z u) (origin z u) false := by
  apply untouched
  all_goals cases u <;> simp only [delay,origin,shift,phase,Bool.false_eq_true,↓reduceIte] <;> omega

theorem generatedStock (z : Int) (u : Frame) :
    Stock (generated z u) (origin z u+367) true := by
  rw [generated,before,←run_add]
  apply untouched
  all_goals cases u <;> simp only [delay,origin,shift,phase,↓reduceIte] <;> omega

theorem changedStock (z : Int) (u : Frame) (a b c d : Bool) :
    Stock (changed z u a b c d) (origin z u+367) true := by
  intro i l
  simp only [changed,write,setAt]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact generatedStock z u i l

theorem replayStock (z : Int) (u : Frame) (a b c d : Bool) :
    Stock (replay z u a b c d) (origin z u+250) false := by
  have h : ∀ i : Int, origin z u+367<i → changed z u a b c d i=generated z u i := by
    intro i l
    simp only [changed,write,setAt]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have g : Stock (run (generated z u) 8) (origin z u+250) false := by
    rw [generated,before,←run_add,←run_add]
    apply untouched
    all_goals cases u <;> simp only [delay,origin,shift,phase,Bool.false_eq_true,↓reduceIte] <;> omega
  intro i l
  rw [replay,downstream h _ _ (by omega)]
  exact g i l

def pattern (y : Bool) : List Int := if y then
    [1,6,14,16,21,26,31,36,41,46,51,56,61,66,74,76,81,86,91,96,101,106,111,119,
      121,126,131,136,141,146,154,156,161,166,171,176,181,186,191,199,201,206,211,216,221,226,231,236]
  else [0,6,11,16,21,26,31,36,41,45,51,56,61,66,71,76]

def bank (i : Nat) (r : Int) := 600+250*(i:Int)+r
def chunk (x : Row) (j : Int) (y : Bool) (i : Nat) :=
  (pattern y).map fun r => x (j+bank i r)
def tail (x : Row) (j : Int) (y : Bool) (n : Nat) :=
  (List.range n).flatMap (chunk x j y)

theorem offsets (y : Bool) :
    (pattern y).Pairwise (·<·) ∧ (∀ i∈pattern y, 0≤i ∧ i<250) ∧
    (pattern y).map (value y)=block y := by
  cases y <;> decide +kernel

theorem ordered {y : Bool} {i k : Nat} {r s : Int}
    (a : r∈pattern y) (b : s∈pattern y) (lt : i<k ∨ (i=k ∧ r<s)) :
    600≤bank i r ∧ bank i r<bank k s := by
  have h := (offsets y).2.1 r a
  have g := (offsets y).2.1 s b
  unfold bank
  omega

theorem stockTail {x : Row} {j : Int} {y : Bool} (h : Stock x j y) (n : Nat) :
    tail x j y n=many (block y) n := by
  apply project
  intro i _
  rw [chunk,←(offsets y).2.2]
  apply List.map_congr_left
  intro r a
  have g := (offsets y).2.1 r a
  rw [h _ (by unfold bank;omega),value,value]
  apply decide_eq_decide.mpr
  unfold bank
  omega

end Rule30.TrackSpool.Window
