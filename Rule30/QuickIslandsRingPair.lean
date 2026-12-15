import Rule30.QuickIslandsRingGate

/-! A late two-input comparison. In an independent diagnostic
copy change site two and then site three one tick later. Equal
inputs restore the full ordinary row. Unequal inputs switch
the future to indefinite reporting. -/
namespace Rule30.Quick.Islands.Ring

def opt (b : Bool) (i : Int) (x : Row) := if b then alter x i else x

def pair (a b : Bool) (x : Row) :=
  opt b 3 (Rule30.step (opt a 2 x))

theorem advance_edit {x : Row} (l : x 1=true) (r : x 3=true) :
    Rule30.step (alter x 2)=alter (Rule30.step x) 3 := by
  funext i
  unfold Rule30.step alter localRule
  by_cases a : i=1
  · subst i
    simp [l]
  by_cases b : i=2
  · subst i
    simp [r]
  by_cases c : i=3
  · subst i
    simp [r]
  simp [show i-1≠2 by omega,b,show i+1≠2 by omega,c]

theorem compare {x : Row} (a b : Bool) (l : x 1=true) (r : x 3=true) :
    pair a b x=if a=b then Rule30.step x else alter (Rule30.step x) 3 := by
  cases a <;> cases b <;> simp [pair,opt,advance_edit l r]
  funext j
  simp only [alter]
  split <;> simp

def ask (k : Nat) := 37+17*k

theorem crossing {x : Row} (h : State terminal false x) (a b : Bool) (k : Nat) :
    let z := run x (ask k)
    ¬watch.fires (opt a 2 z) ∧ ¬watch.fires (pair a b z) ∧
    (a=b → pair a b z=run x (ask k+1)) ∧
    Gate (a ^^ b) (ask k+2) (Rule30.step (pair a b z)) := by
  have p := (pins h (ask k)).2
  have e : offset (ask k)=37 := by unfold offset ask;split <;>omega
  have l : run x (ask k) 1=true := by
    have q := p 0 (by decide)
    rw [e] at q
    exact q
  have r : run x (ask k) 3=true := by
    have q := p 2 (by decide)
    rw [e] at q
    exact q
  dsimp only
  rw [compare a b l r]
  have g : ¬watch.fires (opt a 2 (run x (ask k))) := by
    intro m
    have z : opt a 2 (run x (ask k)) 1=false := m ⟨0,by decide⟩
    cases a <;> simp [opt,alter,l] at z
  have q := gated h (ask k+1)
  have u := q.raise (by unfold offset ask;split <;> omega)
  by_cases c : a=b
  · subst b
    rw [if_pos rfl,Bool.xor_self]
    exact ⟨g,fun m => Bool.false_ne_true (q.report.mp m).1,fun _ => rfl,q.next⟩
  rw [if_neg c,show (a ^^ b)=true by cases a <;> cases b <;> simp_all]
  exact ⟨g,u.1,fun p => False.elim (c p),u.2⟩

theorem compare_forever {x : Row} (h : State terminal false x)
    (a b : Bool) (k t : Nat) :
    watch.fires (run (pair a b (run x (ask k))) t) ↔
      a≠b ∧ (t%17=5 ∨ t%17=12) := by
  have q := crossing h a b k
  cases t with
  | zero => exact iff_of_false q.2.1 (by omega)
  | succ t =>
    have f := (q.2.2.2.runs t).report
    rw [Nat.add_comm t,run_add]
    refine f.trans ?_
    have e : (a ^^ b)=true ↔ a≠b := by cases a <;> cases b <;> decide
    rw [e,signal,ask,show 37+17*k+2+t-26=13+t+17*k by omega,Nat.add_mul_mod_self_left]
    have g : ∀ i : Fin 17, ((13+i.val)%17=0 ∨ (13+i.val)%17=7) ↔
        ((1+i.val)%17=5 ∨ (1+i.val)%17=12) := by decide
    have f := g ⟨t%17,by omega⟩
    dsimp only at f
    rw [Nat.add_mod_mod,Nat.add_mod_mod] at f
    rw [f,and_iff_right (by omega : 26≤37+17*k+2+t)]

end Rule30.Quick.Islands.Ring
