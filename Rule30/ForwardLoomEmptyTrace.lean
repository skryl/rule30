import Rule30.ForwardLoomEmptyAlarm

/-! The first 11 pair generates 0011. As each following 00 pair
is consumed, the source advances two slots and the next tape
generation remains present. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open Switch (State Command applyTo)

/-- One 11 pair before all the optional 00 writes. -/
def input (w : Word) := tailBits ++ frames w

theorem width (w : Word) : (input w).length=4+4*w.length := by
  rw [input,List.length_append,size];rfl

theorem beginPhase (w : Word) : phase 0 (input w)=0 := by
  apply Fin.ext
  dsimp only [phase]
  rw [width]
  simp

theorem issued (w : Word) : expand (writes 0 (input w))=one++copies zero (weight w) := by
  have h := (earlier w []).2
  rw [List.append_nil,writes,show expand []=[] from rfl,List.append_nil] at h
  change one++expand (writes 0 (frames w))=_
  rw [h]

theorem written (w : Word) :
    iterateSource CTS.next (CTS.initial prog (input w)) (input w).length=
      cfg 0 (one++copies zero (weight w)) := by
  have h := consume 0 (input w) []
  rw [List.append_nil,List.nil_append,beginPhase,issued] at h
  exact h

theorem splitZero (u v : Word) : copies zero (weight (u++v))=
    copies zero (weight u)++copies zero (weight v) := by
  rw [weight,List.count_append]
  change copies zero (weight u+weight v)=_
  generalize weight u=n
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

def time (u v : Word) := (input (u++v)).length+2+2*weight u
def generation (u v : Word) := cfg (2+slot (weight u)) (copies zero (weight v)++unit)

theorem generated (u v : Word) :
    iterateSource CTS.next (CTS.initial prog (input (u++v))) (time u v)=generation u v := by
  rw [time,plus,plus,written,splitZero]
  have e (z : Word) : iterateSource CTS.next (cfg 0 (one++z)) 2=cfg 2 (z++unit) := by
    change cfg 2 ((z++zero)++one)=_
    rw [List.append_assoc];rfl
  rw [e,List.append_assoc,(skips _ _ _).1]
  rfl

theorem excludes (w : Word) : done (input w) ↔ weight w%2=1 := by
  change stops 0 (input w) ↔ _
  rw [first,beginPhase,issued,show one=pair true from rfl,evenPair _ (Or.inl rfl)]
  change stops 2 (copies zero (weight w)++unit) ↔ _
  rw [skip,slot]
  split
  · exact iff_of_false (live 0) (by omega)
  exact iff_of_true (consumes 1) (by omega)

end Rule30.ForwardLoom.PairRead.Empty
