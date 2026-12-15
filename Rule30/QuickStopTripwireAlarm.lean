import Rule30.QuickStopTripwireLatch

/-! Termination has an intrinsic signal at a fixed site.
The two possible writes determine respective delays 43 and 54. -/
namespace Rule30.Quick.Stop.Free.Tripwire

variable {x : Row} {j k t : Nat}

theorem pinsStop (x : Row) (j : Nat) :
    stop x j=(!(row x (2*j) 21) || row x (2*j) 24 || row x (2*j) 25) := by
  unfold stop choice select pins
  change decide ((if row x (2*j) 24 || row x (2*j) 25 then Slot.zero
    else if row x (2*j) 21 then Slot.eleven else Slot.ten)≠.eleven)=_
  cases row x (2*j) 21 <;> cases row x (2*j) 24 <;> cases row x (2*j) 25 <;> decide

theorem writer (h : stop x j=true) : choice x j=.zero ∨ choice x j=.ten := by
  have g : choice x j≠.eleven := of_decide_eq_true h
  unfold choice select at *
  split
  · exact Or.inl rfl
  split
  · rename_i e v
    rw [if_neg e,if_pos v] at g
    contradiction
  exact Or.inr rfl

theorem Board.first (a : Board x) (h : First (stop x) j) :
    Displays (row x (empty x j)) .vacant ∧
    (∀i<empty x j,state (pins (row x i))≠.vacant) ∧
    First (trial x) (empty x j+1) := by
  have u := a.waiting h.2
  have b : ∀i≤2*j,state (pins (row x i))≠.vacant := by
    intro i l
    by_cases v : i=2*j
    · rw [v,u.1.2];decide
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
    · rw [e,(u.2 (i/2) (by omega)).1.2];decide
    rw [e,(u.2 (i/2) (by omega)).2.2];decide
  rcases writer h.1 with e|e
  · obtain ⟨k,d,p⟩ := short a h.2 e
    rw [empty,e,show countdown .zero=2 by decide]
    refine ⟨d,fun i l => ?_,p⟩
    rcases (show i≤2*j ∨ i=2*j+1 by omega) with v|rfl
    · exact b i v
    rw [k.2];decide
  obtain ⟨k,d,f,p⟩ := long a h.2 e
  rw [empty,e,show countdown .ten=3 by decide]
  refine ⟨f,fun i l => ?_,p⟩
  rcases (show i≤2*j ∨ i=2*j+1 ∨ i=2*j+2 by omega) with v|rfl|rfl
  · exact b i v
  · rw [k.2];decide
  rw [d.2];decide

theorem Board.signal (a : Board x) (h : First (stop x) j) :
    (∀i<loss x j,run x i 3=idle i) ∧ run x (loss x j) 3=true ∧ idle (loss x j)=false ∧
    (∀t,reports x t ↔ t=loss x j) := by
  have s := (a.first h).2.2
  have u := a.armed.loss s
  rw [show loss x j=11*(empty x j+1)+10 by unfold loss;omega]
  exact ⟨u.2.2,u.1,u.2.1,fun _ => a.armed.word s⟩

theorem Board.dark (a : Board x) (h : ∀j,stop x j=false) :
    (∀i,run x i 3=idle i) ∧ (∀t,¬reports x t) ∧
    ∀i,Displays (row x (2*i)) .one ∧ Displays (row x (2*i+1)) .eleven := by
  have q : ∀i,trial x i=false := fun i => a.before (j:=i) (fun r _ => h r) i (by omega)
  refine ⟨fun i => a.armed.through (k:=i+1) (fun r _ => q r) (by omega),?_,
    fun i => (a.waiting (j:=i+1) (fun r _ => h r)).2 i (by omega)⟩
  intro t p
  obtain ⟨k,s,_⟩ := a.armed.exact_word.mp p
  exact Bool.false_ne_true ((q k).symm.trans s.1)

theorem Board.exact (a : Board x) :
    reports x t ↔ ∃j,First (stop x) j ∧ t=loss x j := by
  constructor
  · intro h
    by_cases v : ∃j,stop x j=true
    · obtain ⟨j,e⟩ := earliest v
      exact ⟨j,e,((a.signal e).2.2.2 t).mp h⟩
    exact False.elim ((a.dark (fun i => Bool.eq_false_iff.mpr (fun u => v ⟨_,u⟩))).2.1 _ h)
  rintro ⟨j,h,rfl⟩
  exact ((a.signal h).2.2.2 _).mpr rfl

end Rule30.Quick.Stop.Free.Tripwire
