import Rule30.ForwardLoomBobbinPop

/-! The physical clock counts FIFO pops. Its n-th sample agrees with
the original five-rule Bobbin queue just after the n-th high command.
It freezes at the last high and lets the zero-only tail drain. -/
namespace Rule30.TagRelay.Apex.Bobbin.Source
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source zeros blank)
open ForwardLoom.Bobbin.Fifo (State Digit scan read phase pop advance finish)

def gap : Word → Nat
  | [] => 0
  | true::_ => 1
  | false::w => if gap w=0 then 0 else gap w+1

theorem splitGap (w : Word) :
    (gap w=0 ∧ ∀c : Digit,(scan c w).ones=[]) ∨
    ∃m v,gap w=m+1 ∧ w=zeros m++true::v := by
  induction w with
  | nil => exact Or.inl ⟨rfl,fun _ => rfl⟩
  | cons b w ih =>
    cases b with
    | true => exact Or.inr ⟨0,w,rfl,rfl⟩
    | false =>
      rcases ih with ⟨a,h⟩|⟨m,v,a,h⟩
      · exact Or.inl ⟨by rw [gap,if_pos a],fun c => h (c+1)⟩
      · exact Or.inr ⟨m+1,v,by rw [gap,a,if_neg (by omega)],by rw [h];rfl⟩

def date (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => date w n + gap (line source w (date w n))

def pops (s : State) : Nat → State
  | 0 => s
  | n+1 => pop (pops s n)

theorem nextDate (w : Word) (n : Nat) :
    read w (date w (n+1))=pop (read w (date w n)) ∧
    ((read w (date w n)).ones≠[] → date w n<date w (n+1)) := by
  rw [date]
  rcases splitGap (line source w (date w n)) with ⟨e,h⟩|⟨m,v,e,h⟩
  · have a : (read w (date w n)).ones=[] := h _
    rw [e,Nat.add_zero,pop,a]
    exact ⟨rfl,fun l => False.elim (l rfl)⟩
  rw [e,←Nat.add_assoc]
  exact ⟨(advance h).2.2,fun _ => by omega⟩

theorem current (w : Word) (n : Nat) : read w (date w n)=pops (scan 0 w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(nextDate w n).1,pops,ih]

/-- Eventual exhaustion of the ordinary queue is exactly exhaustion of
the compressed queue. Its trailing zeros need no further decisions. -/
theorem halt (w : Word) :
    (∃t,line source w t=[]) ↔ ∃n,(pops (scan 0 w) n).ones=[] := by
  constructor
  · rintro ⟨t,h⟩
    by_cases p : ∃n,(pops (scan 0 w) n).ones=[]
    · exact p
    have d (n : Nat) : n≤date w n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have a : (read w (date w n)).ones≠[] := by
          rw [current]
          exact fun e => p ⟨n,e⟩
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih ((nextDate w n).2 a))
    have a := blank w t (date w t-t) h
    rw [Nat.add_sub_of_le (d t)] at a
    exact ⟨t,by rw [←current,ForwardLoom.Bobbin.Fifo.read,a];rfl⟩
  rintro ⟨n,h⟩
  rw [←current] at h
  exact ⟨_,(finish h (line source w (date w n)).length).mpr (Nat.le_refl _)⟩

end Rule30.TagRelay.Apex.Bobbin.Source
