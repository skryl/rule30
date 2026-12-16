import Rule30.PentaLeverFirst
import Rule30.PentaLeverSource
import Rule30.PentaSlantClock

/-! At tick zero, eight distinct sites give eight commands. At tick
one, the sole difference in the entire row is the head of their
three-symbol output. The output then recurs on the ray every 17 ticks. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (launch port)
open HiddenTile.Balance.Lever (header panel)
set_option Elab.async false

def controlSites : List Nat := [72,76,77,79,78,80,81,82]
def outputSites : List Nat := [82,83,84]
def pin (k : Nat) (w : Word) := launch k w.length + 83

variable (a : Bool) (k : Nat) (w : Word)
theorem upper (i : Int) (hi : 0≤i) :
    panel a k w (launch k w.length+i)=header a i := by
  rw [panel,if_neg (by unfold launch;omega),Balance.Lever.source,if_neg (by omega),
    show launch k w.length+i-launch k w.length=i by omega]

theorem heads : read (panel a k w) (launch k w.length) controlSites=control a := by
  simp only [read,controlSites,List.map_cons,List.map_nil,upper a k w _ (Int.ofNat_nonneg _)]
  cases a <;> rfl

theorem outside (i : Int) (h : i<launch k w.length+76 ∨ launch k w.length+82<i) :
    panel a k w i=panel (!a) k w i := by
  by_cases j : i<launch k w.length
  · simp [panel,Balance.Lever.source,j]
  have e (b : Bool) : panel b k w i=header b (i-launch k w.length) := by
    have c := upper b k w (i-launch k w.length) (by omega)
    rwa [show launch k w.length+(i-launch k w.length)=i by omega] at c
  rw [e,e,header,header,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem boundary : Rightmost (panel false k w) (panel true k w) (launch k w.length+82) := by
  constructor
  · rw [upper _ _ _ _ (by decide),upper _ _ _ _ (by decide)]
    decide
  intro i g
  exact outside false k w i (Or.inr g)

theorem echo (t : Nat) (h : t%17=1) :
    read (run (panel a k w) t) (launch k w.length+↑t) outputSites=batch a := by
  have f (i : Int) (hi : 0≤i) :
      run (panel true k w) t (launch k w.length+↑t+i)=lane false 1 i := by
    rw [show launch k w.length+↑t+i=launch k w.length+i+↑t by omega,←Ruler.frame,
      Balance.Lever.east _ _ _ _ _ (by unfold launch;omega),
      Balance.Lever.laneAll _ _ _ _ (by omega),
      show launch k w.length+i-launch k w.length=i by omega,lane,lane,clock,clock,h]
  change [run (panel a k w) t (launch k w.length+↑t+82),
    run (panel a k w) t (launch k w.length+↑t+83),
    run (panel a k w) t (launch k w.length+↑t+84)]=batch a
  cases a
  case true => rw [f _ (by decide),f _ (by decide),f _ (by decide)];rfl
  have b := (boundary k w).after t
  rw [show launch k w.length+82+↑t=launch k w.length+↑t+82 by omega] at b
  have z := b.1
  rw [f _ (by decide)] at z
  change _≠false at z
  simp at z
  rw [z,b.2 _ (by omega),b.2 _ (by omega),
    f _ (by decide),f _ (by decide)]
  rfl

def new (a : Bool) (i : Int) :=
  localRule (header a (i-1)) (header a i) (header a (i+1))

theorem agree : ∀a : Bool, ∀ i : Fin 8, new a (75+i.val)=new (!a) (75+i.val) := by
  decide +kernel

theorem column (i : Int) (hi : 1≤i) :
    run (panel a k w) 1 (launch k w.length+i)=new a i := by
  rw [run,run,step,show launch k w.length+i-1=launch k w.length+(i-1) by omega,
    show launch k w.length+i+1=launch k w.length+(i+1) by omega,
    upper _ _ _ _ (by omega),upper _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
  rfl

theorem collapse : change (panel a k w) 1 (pin k w)=run (panel (!a) k w) 1 := by
  funext i
  rw [change,pin]
  split
  · rename_i e
    rw [e,column _ _ _ _ (by decide),column _ _ _ _ (by decide)]
    cases a <;> rfl
  rename_i e
  by_cases h : launch k w.length+75≤i ∧ i<launch k w.length+83
  · let j : Fin 8 := ⟨(i-launch k w.length-75).toNat,by omega⟩
    rw [show i=launch k w.length+(75+↑j.val) by unfold j;dsimp;omega,
      column _ _ _ _ (by omega),column _ _ _ _ (by omega)]
    exact agree a j
  rw [run,run,step,run,run,step]
  rw [outside _ _ _ (i-1) (by omega),outside _ _ _ i (by omega),outside _ _ _ (i+1) (by omega)]

end Rule30.Penta.Slant.Lever
