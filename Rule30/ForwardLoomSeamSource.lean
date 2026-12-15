import Rule30.ForwardLoomSeamPath

/-! Every surviving 01 at phase two emits 0001. All the newly
appended words are behind the unread originally generated pairs. -/
namespace Rule30.ForwardLoom.Seam

private theorem clear (q : Bool) (z : Word) :
    Path (node q (false::false::z)) 2 (node (!q) z) := by
  constructor
  · cases q <;> simp [after,iterateSource,CTS.next,node,phase,program] <;> decide
  intro t l
  match t with
  | 0 => exact (show ([] : Word)≠[true,true] by decide)
  | 1 => exact (show ([] : Word)≠[true,true] by decide)
  | _+2 => omega

private theorem accept (z : Word) :
    Path (node true (false::true::z)) 2 (node false (z++loop)) := by
  constructor
  · simp [after,iterateSource,CTS.next,node,phase,program] <;> decide
  intro t l
  match t with
  | 0 => exact (show ([] : Word)≠[true,true] by decide)
  | 1 => exact (show loop≠[true,true] by decide)
  | _+2 => omega

theorem issue (q : Bool) (z : Word) :
    issued (after (node q (false::true::z)) 1)=if q then loop else [true,true] := by
  cases q <;> rfl

theorem reject (z : Word) : First (node false (false::true::z)) 1 := by
  refine ⟨issue false z,?_⟩
  intro t l
  rw [show t=0 by omega]
  exact (show ([] : Word)≠[true,true] by decide)

theorem vacant (q : Bool) (w : Word) (n : Nat) :
    Path (entry q (false::w) n) 2 (entry (!q) w n) :=
  clear q (train w++pile n)

theorem occupied (w : Word) (n : Nat) :
    Path (entry true (true::w) n) 4 (entry true w (n+1)) := by
  have r := accept (pad++(train w++pile n))
  rw [List.append_assoc,List.append_assoc,←pile] at r
  exact r.join (clear false (train w++pile (n+1)))

theorem transition (q b : Bool) (w : Word) (n : Nat) (h : hit q b=false) :
    Path (entry q (b::w) n) (cost b) (entry (turn q b) w (n+b.toNat)) := by
  cases b
  · exact vacant q w n
  cases q
  · contradiction
  exact occupied w n

theorem end_accept (n : Nat) :
    Path (entry true [] n) 2 (repeatAt n) :=
  accept (pile n)

theorem expose (n : Nat) : pile (n+1)=loop++pile n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pile,ih,List.append_assoc,←pile,ih]

theorem repeats (n : Nat) :
    Path (repeatAt n) 4 (repeatAt n) ∧
      issued (after (repeatAt n) 3)=loop := by
  have r := (clear false (false::true::pile n)).join (accept (pile n))
  rw [repeatAt,expose]
  constructor
  · rw [show pile n++loop=loop++pile n by rw [←pile,expose]] at r
    exact r
  rfl

theorem forever (n : Nat) : Safe (repeatAt n) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<4
    · exact (repeats n).1.clear _ l
    rw [show t=4+(t-4) by omega,combine,(repeats n).1.same]
    exact ih _ (by omega)

theorem tail_command (n k : Nat) :
    after (repeatAt n) (4*k)=repeatAt n ∧
      issued (after (repeatAt n) (4*k+3))=loop := by
  have e : after (repeatAt n) (4*k)=repeatAt n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,combine,ih,(repeats n).1.same]
  rw [combine,e]
  exact ⟨rfl,(repeats n).2⟩

end Rule30.ForwardLoom.Seam
