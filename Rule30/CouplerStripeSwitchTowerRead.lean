import Rule30.CouplerStripeSwitchTowerCross

/-! The output of a comparison can be inferred from a whole
settled period of any higher target or from the changes alone.
The observation need not begin on a prescribed phase. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Quartet (reg delta Responds)
open Quartet.Signal (isolate)

structure Result (x : Row) (i : Int) (b : Bool) : Prop where
  live : Live x i
  kind : ∃k,i=offset k+(if b then 57 else 237)

variable {x y : Row} {i j : Int} {a b : Bool} {s t u m : Nat}

theorem Result.differ (h : Result x i a) (g : Result y j b)
    (v : a≠b) (p : 0<m) (d : settles x i m≤s+u) (e : settles y j m≤t+u) :
    Responds (reg x (pos x i m) s) (reg y (pos y j m) t) u (2*span m) := by
  obtain ⟨h,k,rfl⟩ := h
  obtain ⟨g,n,rfl⟩ := g
  cases a <;> cases b
  · contradiction
  · exact (crossed (k:=n) (n:=k) g h p e d).reverse
  · exact crossed (k:=k) (n:=n) h g p d e
  contradiction

theorem Result.infer (h : Result x i a) (g : Result y j b)
    (p : 0<m) (d : settles x i m≤s) (e : settles y j m≤t)
    (same : (∀v,v<2*span m → reg x (pos x i m) s v=reg y (pos y j m) t v) ∨
      (∀v,v<2*span m → delta (reg x (pos x i m) s) v=delta (reg y (pos y j m) t) v)) :
    a=b := by
  apply Classical.byContradiction
  intro v
  have w := h.differ g v p (s:=s) (t:=t) (u:=0) d e
  obtain ⟨⟨k,_,l,r⟩,⟨n,_,z,f⟩⟩ := isolate w 0 (Nat.le_refl _)
  exact same.elim (fun w => r (w k (by omega))) (fun w => f (w n (by omega)))

theorem lane {c d : Lane} {n : Nat} (p : Empty c d n) (o : Occupied c d n) :
    Result (entries c d) (mark c n) (c n) :=
  ⟨occupied p o,n,rfl⟩

def root (k l : Nat) := mark (pin k) (min k l)

theorem answer (k l : Nat) : Result (compare k l) (root k l) (decide (k≤l)) := by
  have a : Empty (pin k) (pin l) (min k l) := by
    intro u r
    exact ⟨decide_eq_false (by omega),decide_eq_false (by omega)⟩
  have b : Occupied (pin k) (pin l) (min k l) := by
    rcases Nat.le_total k l with z|z
    · exact Or.inl (decide_eq_true (by omega))
    exact Or.inr (decide_eq_true (by omega))
  have e : pin k (min k l)=decide (k≤l) := by
    unfold pin
    by_cases p : k≤l <;> simp [p] <;> omega
  have z := lane a b
  rw [e] at z
  exact z

end Rule30.WriteChain.Switch.Tower
