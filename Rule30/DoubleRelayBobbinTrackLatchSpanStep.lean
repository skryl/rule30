import Rule30.DoubleRelayBobbinTrackLatchSpanTable

/-! An exact correspondence with the original run. The trailing 16
zeros of each X record become a silent pause just after its high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Span
open HiddenTile.Ivy.Fifo (Word line tick cursor takeOne)
open ForwardLoom.Spur (heads)
set_option Elab.async false

def original (P v : Word) := line (table P) (Weave.input v)
def expanded (P v : Word) := line (program P) (tape v)
def head (P v : Word) (i : Nat) := (original P v i).headD false

def rank (P v : Word) : Nat → Nat
  | 0 => 0
  | i+1 => rank P v i+1+extra i (head P v i)

variable {P v : Word} {i j : Nat} {H : Prop}

theorem rank_mod (P v : Word) (i : Nat) : rank P v i%8=i%8 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rank,extra];split <;> omega

theorem later (P v : Word) (i : Nat) : rank P v i<rank P v (i+1) := by
  rw [rank];omega

theorem grows (P v : Word) (a : i<j) : rank P v i<rank P v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with b|rfl
    · exact Nat.lt_trans (ih b) (later _ _ _)
    exact later _ _ _

theorem bound (P v : Word) (i : Nat) : i≤rank P v i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := later P v i;omega

theorem cover (P v : Word) (j : Nat) : ∃i,rank P v i≤j ∧ j<rank P v (i+1) := by
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,later P v 0⟩
  | succ j ih =>
    obtain ⟨i,a,b⟩ := ih
    by_cases g : j+1<rank P v (i+1)
    · exact ⟨i,by omega,g⟩
    have := later P v (i+1)
    exact ⟨i+1,by omega,by omega⟩

theorem rule (P v : Word) (i : Nat) :
    HiddenTile.Ivy.Fifo.table (program P) (rank P v i)=
      stretch 0 (HiddenTile.Ivy.Fifo.table (table P) i) := by
  have a : cursor (program P) (rank P v i)=cursor (table P) i := Fin.ext (rank_mod P v i)
  rw [HiddenTile.Ivy.Fifo.table,a]
  rfl

theorem multiple (P : Word) (i : Nat) :
    (HiddenTile.Ivy.Fifo.table (table P) i).length%4=0 := by
  let r := cursor (table P) i
  have a : ((List.ofFn (table P).rules).map List.length)[r.val]? =
      some ((table P).rules r).length := by
    rw [List.getElem?_map,List.getElem?_ofFn,dif_pos r.isLt];rfl
  rw [Latch.lengths] at a
  have b : r.val<8 := r.isLt
  have u : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 := by omega
  change ((table P).rules r).length%4=0
  rcases u with t|t|t|t|t|t|t|t <;> rw [t] at a <;> simp at a <;> omega

theorem aligned (h : Emitter P v H) (i : Nat) :
    (i+(original P v i).length)%4=0 := by
  induction i with
  | zero => change (0+(Weave.input v).length)%4=0;rw [Weave.length];omega
  | succ i ih =>
    obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
    rw [e,List.length_cons] at ih
    have f : original P v (i+1)=takeOne (HiddenTile.Ivy.Fifo.table (table P) i)
        (original P v i) := tick _ _ _
    have := multiple P i
    rw [f,e,takeOne]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_append] <;> omega

theorem blanks {p : CTS.Program} {w u : Word} {t n : Nat}
    (a : line p w t=Z n++u) : line p w (t+n)=u := by
  induction n generalizing t with
  | zero => exact a
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega]
    apply ih
    rw [tick,a,Z,List.replicate_succ,List.cons_append]
    rfl

theorem silent {p : CTS.Program} {w u : Word} {t n : Nat}
    (a : line p w t=Z n++u) (l : t≤j) (r : j<t+n) :
    heads p w j=false := by
  have y : line p w t=Z (j-t)++(Z (n-(j-t))++u) := by
    rw [←List.append_assoc,←Z_add,Nat.add_sub_of_le (by omega)]
    exact a
  have b := blanks y
  rw [Nat.add_sub_of_le l] at b
  rw [heads,b,show n-(j-t)=n-(j-t)-1+1 by omega,Z,List.replicate_succ,List.cons_append]
  rfl

theorem advance (h : Emitter P v H) (i : Nat)
    (a : expanded P v (rank P v i)=stretch i (original P v i)) :
    expanded P v (rank P v i+1)=Z (extra i (head P v i))++stretch (i+1) (original P v (i+1)) := by
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
  have t := aligned h i
  rw [e,List.length_cons] at t
  have f : original P v (i+1)=takeOne (HiddenTile.Ivy.Fifo.table (table P) i)
      (original P v i) := tick _ _ _
  have g : expanded P v (rank P v i+1)=
      takeOne (HiddenTile.Ivy.Fifo.table (program P) (rank P v i))
        (expanded P v (rank P v i)) := tick _ _ _
  rw [g,rule,a,f,head,e,stretch,takeOne,takeOne]
  cases b
  · rfl
  simp only [if_true,List.headD_cons,List.append_assoc,append]
  rw [shift _ (i:=i+1+u.length) (j:=0) (by omega)]

theorem retained (h : Emitter P v H) (i : Nat) :
    expanded P v (rank P v i)=stretch i (original P v i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rank];exact blanks (p:=program P) (w:=tape v) (advance h i ih)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Span
