import Rule30.QuickIslandsLoad

/-! Every phase-one input is tested against the running parity
of the actual source output lengths, held at stationary sites. -/
namespace Rule30.Quick.Islands.Tag

variable {w : Tape} {i j : Nat}

theorem before (a : i≤w.length) : reg (load w) false (firstSlot i)=true := by
  induction i with
  | zero => rw [firstSlot,reg,front];rfl
  | succ i ih =>
    change reg _ _ (firstSlot i+1)=_
    rw [reg,one (by omega : i<w.length),ih (by omega),pass1]
    split <;> simp

theorem parity_scan (e : w.length%2=0) (a : i≤w.length) :
    reg (load w) false (secondSlot w i)=true ↔ (w.length+total w i)%4=2 := by
  induction i with
  | zero =>
    change reg _ _ (w.length+1+1)=true ↔ (w.length+0)%4=2
    have y : reg (load w) false (w.length+1)=true := before (i:=w.length) (Nat.le_refl _ : w.length≤w.length)
    rw [reg,separate,y,toggle_next]
    by_cases m : w.length%4=2 <;> simp [m]
  | succ i ih =>
    change reg _ _ (secondSlot w i+1)=true ↔ _
    have l : i<w.length := by omega
    have y := ih (by omega)
    have v := even w i
    rw [reg,two l,count,output,original l,pass2]
    by_cases m : i%4=0
    · rw [if_pos m,toggle_next]
      cases b : bit w i
      · simpa [b] using y
      have z : rule (i%4)=[false,false] := by rw [m];rfl
      rw [if_pos rfl,z,Bool.xor_true]
      change (!_) = true ↔ (w.length+(total w i+2))%4=2
      cases b : reg (load w) false (secondSlot w i) <;>
        rw [b] at y <;> simp at y ⊢ <;> omega
    rw [if_neg m]
    by_cases n : i%4=1
    · rw [if_pos n,if_pos e,inspect_next,y]
      have z : rule (i%4)=[true,false,false,false] := by rw [n];rfl
      rw [z]
      cases bit w i <;> simp <;> omega
    rw [if_neg n,blank_next,y,rule,if_neg m,if_neg n]
    simp

theorem compare (e : w.length%2=0) (a : i<w.length) (p : i%4=1) :
    let y := run (board (load w)) (240*slot (secondSlot w i))
    (y 7=true ↔ (w.length+total w i)%4=2) ∧ y 9=y 7 ∧
    (watch.fires (run y 77) ↔ Later w i) := by
  have h := register (load w) (secondSlot w i)
  have m := parity_scan e (Nat.le_of_lt a)
  dsimp only
  rw [h.1,h.2.1,m,←run_add]
  refine ⟨Iff.rfl,rfl,?_⟩
  change watch.fires (run _ (date (secondSlot w i))) ↔ _
  rw [when,two a,pass2,if_neg (by omega),if_pos p,if_pos e,inspect_report,
    Bool.and_eq_true,m]
  simp [Later,a,p]

theorem direct (a : i<w.length) :
    (load w (firstSlot i)).report (reg (load w) false (firstSlot i))=true ↔ Direct w i := by
  rw [one a,before (Nat.le_of_lt a),pass1]
  split <;> simp_all [Direct]

theorem later (a : i<w.length) :
    (load w (secondSlot w i)).report (reg (load w) false (secondSlot w i))=true ↔ Later w i := by
  rw [two a,pass2]
  by_cases e : w.length%2=0
  · split
    · simp_all [Later]
    split
    · rw [inspect_report,Bool.and_eq_true,parity_scan e (Nat.le_of_lt a)]
      simp_all [Later]
    simp_all [Later]
  have v : ¬Later w i := fun h => e h.data.1
  split <;> try split
  all_goals simp_all

theorem event (w : Tape) (j : Nat) :
    (load w j).report (reg (load w) false j)=true ↔
      (∃ i,Direct w i ∧ j=firstSlot i) ∨ (∃ i,Later w i ∧ j=secondSlot w i) := by
  constructor
  · intro h
    by_cases z : j=0
    · rw [z,front,toggle_report] at h;contradiction
    by_cases a : j<w.length+1
    · have e : j=firstSlot (j-1) := by unfold firstSlot;omega
      exact .inl ⟨_,(direct (by omega : j-1<w.length)).mp (by rwa [←e]),e⟩
    by_cases b : j=w.length+1
    · rw [b,separate,toggle_report] at h;contradiction
    by_cases c : j<2*w.length+2
    · have e : j=secondSlot w (j-(w.length+2)) := by unfold secondSlot;omega
      exact .inr ⟨_,(later (by omega : j-(w.length+2)<w.length)).mp (by rwa [←e]),e⟩
    rw [load,if_neg z,if_neg a,if_neg b,if_neg c] at h
    unfold pass3 at h
    repeat' split at h
    all_goals simp at h
  rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact (direct h.1).mpr h
  exact (later h.1).mpr h

end Rule30.Quick.Islands.Tag
