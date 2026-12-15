import Rule30.TagRelayStockBound

/-! The program with n copies of rule 1 and one final empty rule
consumes all three traversals on the queue 111. -/
namespace Rule30.TagRelay.Stock
open HiddenTile.Holly.Home.Queue (Fits)
open HiddenTile.Ivy.Fifo (line table tick cursor)

def slow (n : Nat) : CTS.Program := ⟨n+1,by omega,fun i => if i.val<n then [true] else []⟩

private def ones (k : Nat) := List.replicate (3-k) true

private theorem atRule (n q r : Nat) (h : r≤n) :
    table (slow n) ((n+1)*q+r)=(if r<n then [true] else []) := by
  simp [table,cursor,slow,Nat.mul_add_mod,Nat.mod_eq_of_lt (show r<n+1 by omega)]

private theorem shorter (q : Nat) : (ones q).tail=ones (q+1) := by
  by_cases l : q<3
  · exact (by decide : ∀i : Fin 3,(ones i.val).tail=ones (i.val+1)) ⟨q,l⟩
  simp [ones,show 3-q=0 by omega,show 3-(q+1)=0 by omega]

private theorem within (n q : Nat)
    (e : line (slow n) [true,true,true] ((n+1)*q)=ones q)
    (r : Nat) (h : r≤n) : line (slow n) [true,true,true] ((n+1)*q+r)=ones q := by
  induction r with
  | zero => exact e
  | succ r ih =>
    rw [←Nat.add_assoc,tick,atRule _ _ _ (by omega),if_pos (by omega),ih (by omega)]
    by_cases l : q<3
    · exact (by decide : ∀i : Fin 3,HiddenTile.Ivy.Fifo.takeOne [true] (ones i.val)=ones i.val)
        ⟨q,l⟩
    rw [ones,show 3-q=0 by omega]
    rfl

private theorem round (n q : Nat) :
    line (slow n) [true,true,true] ((n+1)*q)=ones q := by
  induction q with
  | zero => rw [Nat.mul_zero];rfl
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,tick,atRule _ _ _ (by omega),if_neg (by omega),
      within n q ih n (by omega),←shorter]
    cases ones q with
    | nil => rfl
    | cons b l => cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne]

theorem sharp (n : Nat) :
    Fits (slow n) [true,true,true] ∧
      ∀j,line (slow n) [true,true,true] j=[] ↔ 3*(n+1)≤j := by
  constructor
  · intro k
    let q := k/(n+1)
    let r := k%(n+1)
    have e : k=(n+1)*q+r := (Nat.div_add_mod _ _).symm
    have h : r≤n := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    rw [e,within n q (round n q) r h,HiddenTile.Holly.Home.Queue.classify]
    by_cases l : q<3
    · have f : ∀i : Fin 3,ones i.val=[true] ∨ ones i.val=[true,true] ∨
          ones i.val=[true,true,true] := by decide
      rcases f ⟨q,l⟩ with a|a|a <;> simp [show ones q=_ from a]
    simp [ones,show 3-q=0 by omega]
  intro j
  constructor
  · intro h
    apply Decidable.byContradiction
    intro u
    have a := stays h (show j≤(n+1)*2+n by omega)
    rw [within n 2 (round n 2) n (by omega)] at a
    contradiction
  intro l
  exact stays (show line (slow n) [true,true,true] ((n+1)*3)=[] from round n 3) (by omega)

end Rule30.TagRelay.Stock
