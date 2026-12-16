import Rule30.CouplerBeatResult

/-! Causal check on one control. Editing the first low is a separate
diagnostic trajectory. The passive detector itself changes no site. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def write (x : Row) (a : Int) (u : Bool) : Row :=
  fun i => if i=a+3 then u else x i

def diagnostic (x : Row) (a : Int) (k t : Nat) (u : Bool) : Row :=
  if t<8*k then run x t else run (write (run x (8*k)) a u) (t-8*k)

def observed (x : Row) (a : Int) (k t : Nat) (u : Bool) :=
  0<t ∧ diagnostic x a k (t-1) u (a-1)=false ∧ diagnostic x a k t u (a-1)=false

theorem writeReady (h : Ready x a) (u : Bool) : Ready (write x a u) a := by
  intro i e
  rw [write,if_neg (by omega),h i e]

theorem changes (h : FirstLow x a k) :
    diagnostic x a k (8*k) true (a+3)≠run x (8*k) (a+3) ∧
      ∀j,j≠a+3 → diagnostic x a k (8*k) true j=run x (8*k) j := by
  have d : run x (8*k) (a+3)=false := h.1
  simp [diagnostic,write,run,d]
  intro j l w
  exact False.elim (l w)

theorem backward (x : Row) (a : Int) (k : Nat) (u : Bool) (d : t≤8*k) :
    diagnostic x a k t u (a-1)=run x t (a-1) := by
  rw [diagnostic]
  split
  · rfl
  rename_i w
  rw [show t=8*k by omega,Nat.sub_self,run,write,if_neg (by omega)]

theorem observeAfter (u : Bool) (d : 8*k<t) :
    observed x a k t u ↔ Pair (write (run x (8*k)) a u) (a-1) (t-8*k) := by
  rw [observed,Pair,diagnostic,diagnostic,if_neg (by omega),if_neg (by omega),
    show t-1-8*k=t-8*k-1 by omega,and_iff_right (by omega : 0<t),
    and_iff_right (by omega : 0<t-8*k)]

theorem veto (h : Ready x a) (g : FirstLow x a k) (l : t<8*(k+2)) :
    ¬observed x a k t true := by
  by_cases z : t≤8*k
  · rw [observed,backward x a k _ (by omega : t-1≤8*k),backward x a k _ z]
    exact protectedTime h g.2 (by omega)
  rw [observeAfter _ (by omega)]
  have w : Through (write (run x (8*k)) a true) a 1 := by
    intro i e
    rw [show i=0 by omega]
    simp [Low,run,write]
  exact protectedTime (writeReady (ready h g.2) _) w (by omega)

theorem inject (h : Ready x a) (g : Through x a k) :
    observed x a k (8*(k+1)) false ∧ ∀t<8*(k+1),¬observed x a k t false := by
  have r := writeReady (ready h g) false
  have y : FirstLow (write (run x (8*k)) a false) a 0 :=
    ⟨by simp [Low,run,write],fun j l => by omega⟩
  have p := timed r y
  constructor
  · rw [observeAfter _ (by omega),show 8*(k+1)-8*k=8*(0+1) by omega]
    exact p.1
  intro j l
  by_cases z : j≤8*k
  · rw [observed,backward x a k _ (by omega : j-1≤8*k),backward x a k _ z]
    exact protectedTime h g l
  rw [observeAfter _ (by omega)]
  exact p.2 _ (by omega)

end Rule30.Coupler.Beat
