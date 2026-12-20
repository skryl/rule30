import Rule30.LampStopMeterDispatchRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
With no common high, the detector stays silent for all time regardless
of the instructions and both infinite streams. No finite test horizon
or bound on the number of instructions occurs in the statement.
-/

namespace Field.Machine.Finite.Beacon.Dispatch

variable {L k : Nat} {p q : Bits} {f : Program L}

theorem lower (f : Program L) (k : Nat) (c : Bool) : 8*k≤(follow f k c).pulses := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    have h := ih ((f k).act c).data
    rw [follow]
    dsimp only
    omega

def mark (p : Bits) (k : Nat) : Bits := fun j => if j=k then true else p j

theorem silent (f : Program L) (a : ∀k,(p k && q k)=false)
    (t : Nat) (b : Bool) : ¬Signal (board f p q) t b := by
  apply silence _ t b
  intro u
  have e : Selected (mark p u) (mark q u) u := by
    refine ⟨if_pos rfl,if_pos rfl,?_⟩
    intro j l
    simp only [mark,if_neg (by omega : j≠u)]
    exact a j
  refine ⟨_,_,_,?_,?_,report f e⟩
  · intro j l
    rw [board,board,place,place]
    split
    · rfl
    dsimp only
    have w : (j-21).toNat/(152+L)≠u := by
      have s := Nat.div_le_self (j-21).toNat (152+L)
      omega
    rw [labels,labels,mark,mark,if_neg w,if_neg w]
  · have z := lower f u ((f u).act true).data
    dsimp only [due,answerAt,onward,compose]
    omega

theorem least (h : ∃m,p m=true ∧ q m=true) : ∃m,Selected p q m := by
  obtain ⟨k,a,b⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃j,j<k ∧ p j=true ∧ q j=true
    · obtain ⟨j,l,f,g⟩ := h
      exact ih j l f g
    refine ⟨k,a,b,?_⟩
    intro j l
    have z : ¬(p j=true ∧ q j=true) := fun e => h ⟨j,l,e⟩
    cases x : p j <;> cases y : q j <;> simp_all

theorem rings (f : Program L) (p q : Bits) :
    (∃t c,Signal (board f p q) t c) ↔ ∃k,p k=true ∧ q k=true := by
  constructor
  · rintro ⟨t,c,l⟩
    by_cases e : ∃k,p k=true ∧ q k=true
    · exact e
    have d (j : Nat) : (p j && q j)=false := by
      cases a : p j <;> cases b : q j <;> first | rfl | exact (e ⟨j,a,b⟩).elim
    exact (silent f d t c l).elim
  intro h
  obtain ⟨m,a⟩ := least h
  exact ⟨_,_,(report f a).1⟩

theorem characterize (f : Program L) (p q : Bits) (t : Nat) (c : Bool) :
    First (board f p q) t c ↔
      ∃m, Selected p q m ∧
        let y := answerAt f m 4 true
        t=due 5 y.pulses y.data-7 ∧ c=y.data := by
  constructor
  · intro h
    obtain ⟨m,e⟩ := least ((rings f p q).mp ⟨_,_,h.1⟩)
    exact ⟨m,e,(unique (report f e) t c).mp h⟩
  rintro ⟨m,e,rfl,rfl⟩
  exact report f e

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
