import Rule30.DoubleRelayBobbinTrackLatchDuoTable

/-! Track both boundaries of each padded command and its unique
retained bit. The original queue is recovered at each left boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word line tick cursor takeOne)
open ForwardLoom.Spur (heads)
set_option Elab.async false

def original (P v : Word) := line (table P) (Weave.input v)
def expanded (P v : Word) := line (program P) (tape v)
def head (P v : Word) (i : Nat) := (original P v i).headD false

def rank (P v : Word) : Nat → Nat
  | 0 => 0
  | i+1 => rank P v i+pre i (head P v i)+1+post i (head P v i)

def pos (P v : Word) (i : Nat) := rank P v i+pre i (head P v i)

variable {P v : Word} {i j : Nat} {H : Prop}

theorem rank_mod (P v : Word) (i : Nat) : rank P v i%8=i%8 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rank,pre,post];split <;> split <;> omega

theorem rank_later (P v : Word) (i : Nat) : rank P v i<rank P v (i+1) := by
  rw [rank];omega

theorem rank_grows (P v : Word) (a : i<j) : rank P v i<rank P v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with b|rfl
    · exact Nat.lt_trans (ih b) (rank_later _ _ _)
    exact rank_later _ _ _

theorem bound (P v : Word) (i : Nat) : i≤rank P v i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := rank_later P v i;omega

theorem cover (P v : Word) (j : Nat) : ∃i,rank P v i≤j ∧ j<rank P v (i+1) := by
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,rank_later P v 0⟩
  | succ j ih =>
    obtain ⟨i,a,b⟩ := ih
    by_cases g : j+1<rank P v (i+1)
    · exact ⟨i,by omega,g⟩
    have := rank_later P v (i+1)
    exact ⟨i+1,by omega,by omega⟩

theorem pos_mod (P v : Word) (i : Nat) : pos P v i%8=i%8 := by
  have := rank_mod P v i
  rw [pos,pre];split <;> omega

theorem later (P v : Word) (i : Nat) : pos P v i<pos P v (i+1) := by
  rw [pos,pos,rank];omega

theorem grows (P v : Word) (a : i<j) : pos P v i<pos P v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with b|rfl
    · exact Nat.lt_trans (ih b) (later _ _ _)
    exact later _ _ _

theorem rule (P v : Word) (i : Nat) :
    HiddenTile.Ivy.Fifo.table (program P) (pos P v i)=
      stretch 0 (HiddenTile.Ivy.Fifo.table (table P) i) := by
  have a : cursor (program P) (pos P v i)=cursor (table P) i := Fin.ext (pos_mod P v i)
  rw [HiddenTile.Ivy.Fifo.table,a]
  rfl

theorem at_bit {b : Bool} {u : Word}
    (a : expanded P v (rank P v i)=stretch i (original P v i))
    (e : original P v i=b::u) :
    expanded P v (pos P v i)=b::(Z (post i b)++stretch (i+1) u) := by
  apply Span.blanks (p:=program P) (w:=tape v) (t:=rank P v i) (n:=pre i (head P v i))
  change expanded P v _=_
  rw [a,head,e,stretch]
  rfl

theorem advance (h : Emitter P v H) (i : Nat)
    (a : expanded P v (rank P v i)=stretch i (original P v i)) :
    expanded P v (pos P v i+1)=Z (post i (head P v i))++stretch (i+1) (original P v (i+1)) := by
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (show original P v i≠[] from h.ongoing i)
  have t : (i+(original P v i).length)%4=0 := Span.aligned h i
  rw [e,List.length_cons] at t
  have f : original P v (i+1)=takeOne (HiddenTile.Ivy.Fifo.table (table P) i)
      (original P v i) := tick _ _ _
  have g : expanded P v (pos P v i+1)=
      takeOne (HiddenTile.Ivy.Fifo.table (program P) (pos P v i))
        (expanded P v (pos P v i)) := tick _ _ _
  rw [g,rule,at_bit a e,f,head,e,takeOne,takeOne]
  cases b
  · rfl
  simp only [if_true,List.headD_cons,List.append_assoc,append]
  rw [shift _ (i:=i+1+u.length) (j:=0) (by omega)]

theorem retained (h : Emitter P v H) (i : Nat) :
    expanded P v (rank P v i)=stretch i (original P v i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rank];exact Span.blanks (t:=pos P v i+1) (n:=post i (head P v i)) (p:=program P) (w:=tape v) (advance h i ih)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
