import Rule30.QuickStopFifthTable
import Rule30.QuickStopGap

/-! After the pulse, each eleven-tick block at site 5 differs
from its immediate successor. A second pulse is allowed in either
block. The timer can start a comparison on any tick. -/
namespace Rule30.Quick.Stop.Fifth

private theorem entry0 {x : Row} (h : (state true).Holds (low x)) :
    (box false false 0).possible x (key x) := by
  obtain ⟨u,v,w⟩ := initial ⟨Filter.sample x 9,Filter.short x 9⟩ (starts h)
  refine ⟨⟨_,u⟩,v,?_⟩
  exact (show ∀ a b : Nat,a=full → b<128 → a.testBit b=true from by
    intro a b f e
    rw [f,show full=2^128-1 by decide,Nat.testBit_two_pow_sub_one]
    simp [e]) _ _ w (short x)

private theorem rootSame (a b : Bool) : box a b 0=box false false 0 := by
  have r : ∀ a b : Bool, (box a b 0).size=(box false false 0).size ∧
      (box a b 0).words=(box false false 0).words ∧
      (box a b 0).classes=(box false false 0).classes := by decide +kernel
  have y (s t : Sheet) (q : s.size=t.size ∧ s.words=t.words ∧ s.classes=t.classes) :
      s=t := by cases s;cases t;simp at q ⊢;exact q
  exact y _ _ (r a b)

private theorem lastSize : ∀ a b : Bool, (box a b 22).size=0 := by decide +kernel

private theorem impossible {a b : Bool} {x : Row} (l : a=true → b=false)
    (h : (state true).Holds (low x))
    (c : ∀ t<22,run x t 2=driver a b t)
    (e : ∀ t<11,run x t 5=run x (t+11) 5) : False := by
  have eq (t : Nat) (q : t<22) : run x t 5=run x (t%11) 5 := by
    by_cases f : t<11
    · rw [Nat.mod_eq_of_lt f]
    rw [e _ (by omega : t%11<11),show t%11+11=t by omega]
  have reached (t : Nat) (g : t≤22) : (box a b t).possible (run x t) (key x) := by
    induction t with
    | zero =>
      rw [rootSame]
      exact entry0 h
    | succ t ih =>
      apply Sheet.advance (checked l t g) (ih (by omega)) (c t g)
      rw [eq _ g]
      exact measured x _ (by omega)
  obtain ⟨i,_⟩ := reached 22 (by omega)
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (lastSize a b))

variable {p : Stream} {x : Row} {k : Nat}

theorem adjacent (h : Installed p x) (sp : Spaced p) (m : memory p k=true) :
    ∃ i,i<11 ∧ run x (11*k+i) 5≠run x (11*k+i+11) 5 := by
  apply Classical.byContradiction
  intro hn
  have e := (h.aligned k).2
  rw [m] at e
  apply impossible (sp k) e
  · intro t l
    rw [driver,←run_add]
    split
    next a =>
      rw [Nat.mod_eq_of_lt a]
      have z := h.read k t 1 a (by decide) (Or.inr (Or.inl (by decide)))
      rw [m] at z
      cases y : p k <;> rw [y] at z <;> exact z
    next a =>
      have u : memory p (k+1)=true := by rw [memory,m,Bool.true_or]
      have z := h.read (k+1) (t%11) 1 (by omega) (by decide) (Or.inr (Or.inl (by decide)))
      rw [u,show 11*(k+1)+t%11=11*k+t by omega] at z
      cases y : p (k+1) <;> rw [y] at z <;> exact z
  intro t l
  rw [←run_add x (11*k),←run_add x (11*k),←Nat.add_assoc]
  exact Classical.byContradiction (fun a => hn ⟨_,l,a⟩)

theorem irreversible (h : Installed p x) (sp : Spaced p) (a : p k=true)
    {t : Nat} (l : 11*k+8≤t) : ∃ i,i<21 ∧ run x (t+i) 5≠run x (t+i+11) 5 := by
  let j := (t+10)/11
  have y : k<j ∧ t≤11*j ∧ 11*j≤t+10 := by unfold j;omega
  obtain ⟨i,e,q⟩ := adjacent h sp ((stored p j).mpr ⟨k,y.1,a⟩)
  refine ⟨11*j+i-t,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤11*j+i)]
  exact q

end Rule30.Quick.Stop.Fifth
