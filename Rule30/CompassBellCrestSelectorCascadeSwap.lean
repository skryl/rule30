import Rule30.CompassBellCrestSelectorCascade

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def odd (t : Nat) := decide (t%2=1)

theorem parity (t : Nat) : odd (t+1)=(!odd t) := by
  unfold odd
  by_cases h : t%2=1
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

theorem counter (x : Row) (j : Int) (t : Nat) :
    frame (toggle x j) t j=(!frame x t j) := by
  have f : Above (toggle x j) x (j+1) := by
    intro i hi
    rw [toggle,if_neg (by omega)]
  rw [f.change,toggle,if_pos rfl]
  exact (show ∀ u v : Bool,(u ^^ (!v ^^ v))=(!u) by decide) _ _

theorem crossed (x : Row) (j : Int) (t : Nat) :
    trail (toggle x j) j t=(trail x j t ^^ odd t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trail,trail,ih,parity,counter]
    exact (show ∀ a b c : Bool,(a ^^ b ^^ !!c)=(a ^^ !c ^^ !b) by decide) _ _ _

theorem swap (x : Row) (j : Int) (t : Nat) :
    request (toggle x j) j t=(request x j t ^^ !odd t) := by
  rw [request,request,crossed,counter]
  exact (show ∀ a b c : Bool,(!a ^^ (b ^^ c))=(a ^^ b ^^ !c) by decide) _ _ _

theorem high (x : Row) (j : Int) : Delta (toggle x (j-1)) x j true false := by
  refine ⟨?_,?_,?_⟩
  · intro i hi;rw [toggle,if_neg (by omega)]
  · rw [toggle,if_neg (by omega),Bool.xor_false]
  rw [toggle,if_pos rfl];cases x (j-1) <;> rfl

theorem active (x : Row) (j : Int) (t : Nat) :
    frame (toggle x (j-1)) (t+1) (j-2)≠frame x (t+1) (j-2) ↔ request x j t=false := by
  rw [(high x j).effect,(high x j).same.request]
  exact (show ∀ a b : Bool,(a ^^ action true false b)≠a ↔ b=false by decide) _ _

theorem reversed (x : Row) (j : Int) (t : Nat) (l : t%2=0) :
    frame (toggle (toggle x j) (j-1)) (t+1) (j-2)≠frame (toggle x j) (t+1) (j-2) ↔
    frame (toggle x (j-1)) (t+1) (j-2)=frame x (t+1) (j-2) := by
  rw [active,swap,odd,decide_eq_false (by omega)]
  have h := active x j t
  cases q : request x j t <;> rw [q] at h <;> simp_all

end Rule30.HiddenTile.Selector.Cascade
