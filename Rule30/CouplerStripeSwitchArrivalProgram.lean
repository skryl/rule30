import Rule30.CouplerStripeSwitchArrivalToken

/-! Disjoint slots on the common periodic background. Their
contents may be selected separately before evolution begins. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Triple (field)

abbrev Program := Nat → Option Input

def sheet (a : Program) (j : Int) :=
  if j<0 ∨ j%980<140 ∨ 388<j%980 then background j else
  match a (j.toNat/980) with
  | none => background j
  | some m => field m (j%980)

structure Leading (a : Program) (n : Nat) (m : Input) : Prop where
  earlier : ∀i,i<n → a i=none
  here : a n=some m

variable {a : Program} {n : Nat} {m : Input}

theorem remote (h : ∀i,n≤i → a i=none) (j : Int) (v : j<0 ∨ offset n≤j) :
    sheet a j=background j := by
  unfold sheet
  split
  · rfl
  rw [h _ (by unfold offset at v;omega)]

theorem empty (h : ∀i,a i=none) : sheet a=background := by
  funext j
  exact remote (n:=0) (fun i _ => h i) j (by unfold offset;omega)

theorem write (h : a n=some m) (i : Int) (l : 140≤i) (u : i≤388) :
    sheet a (offset n+i)=field m i := by
  unfold offset sheet
  rw [if_neg (by omega),show (980*↑n+i).toNat/980=n by omega,h,
    show (980*↑n+i)%980=i by omega]

theorem Leading.vacant (h : Leading a n m) (j : Int) (z : j<offset n+140) :
    sheet a j=background j := by
  unfold sheet
  split
  · rfl
  rw [h.earlier _ (by unfold offset at z;omega)]

theorem Leading.focused (h : Leading a n m) : Agree 388 (focus (sheet a) n) (field m) := by
  intro i u
  unfold focus
  by_cases e : 140≤i
  · exact write h.here i e u
  rw [h.vacant _ (by omega),sameBase (offset n+i) i (by unfold offset;omega),
    Triple.given m i (by omega)]

theorem Leading.trace (h : Leading a n m) (t : Nat) (i : Int) (u : i≤388) :
    Rule30.run (sheet a) t (offset n+i-↑t)=ray (field m) t i := by
  rw [←h.focused.after t i u,translated]
  rfl

end Rule30.WriteChain.Switch.Arrival
