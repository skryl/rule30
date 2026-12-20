import Rule30.LampStopMeterLiveCap

/-!
A zero test with no assumed start signal. A missing request,
like a positive excess, cannot cause the stationary word at any time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Field.Machine.Finite.Beacon.Dispatch

variable {L m N : Nat} {p q : Bits}

def monitor (f : Program L) (p q : Bits) (N : Nat) := Cap.final (board f p q) 20 N

theorem nominal (f : Program L) (h : Selected p q m)
    (l : N≤(answerAt f m 4 true).pulses) :
    Cap.rings (monitor f p q N) ↔ (answerAt f m 4 true).pulses=N := by
  exact Cap.signal (x:=board f p q) (c:=(answerAt f m 4 true).data)
    (active (selected h) (start h)) l

theorem missing (f : Program L) (h : ∀j,(p j && q j)=false) (N : Nat) :
    ¬Cap.rings (monitor f p q N) := by
  rintro ⟨t,y⟩
  let r := N+t+8
  have s : Selected (mark p r) (mark q r) r := by
    refine ⟨if_pos rfl,if_pos rfl,?_⟩
    intro j l
    simp only [mark,if_neg (by omega : j≠r)]
    exact h j
  have e : N<(answerAt f r 4 true).pulses := by
    have g := lower f r ((f r).act true).data
    dsimp only [answerAt,onward,compose]
    unfold r at *
    omega
  apply Nat.ne_of_gt e
  apply (nominal f s (Nat.le_of_lt e)).mp
  refine ⟨t,?_⟩
  intro u
  have a : run (monitor f (mark p r) (mark q r) N) (t+u) 0=
      run (monitor f p q N) (t+u) 0 := by
    apply light_cone
    intro j _ l
    by_cases b : j≤286
    · exact Cap.independent _ _ _ _ _ _ b
    rw [monitor,monitor,Cap.source _ _ _ _ (by omega),Cap.source _ _ _ _ (by omega),
      board,board,place,place]
    split
    · rfl
    dsimp only
    have w : (j+↑(20:Nat)-286-21).toNat/(152+L)≠r := by
      have z := Nat.div_le_self (j+↑(20:Nat)-286-21).toNat (152+L)
      unfold r
      omega
    rw [labels,labels,mark,mark,if_neg w,if_neg w]
  exact a.trans (y u)

theorem test (f : Program L) (p q : Bits) (N : Nat)
    (h : ∀m,Selected p q m → N≤(answerAt f m 4 true).pulses) :
    Cap.rings (monitor f p q N) ↔ ∃m,Selected p q m ∧ (answerAt f m 4 true).pulses=N := by
  constructor
  · intro g
    by_cases a : ∃m,p m=true ∧ q m=true
    · obtain ⟨m,v⟩ := least a
      exact ⟨m,v,(nominal f v (h _ v)).mp g⟩
    have z (j : Nat) : (p j && q j)=false := by
      cases b : p j <;> cases c : q j <;> first |rfl|exact (a ⟨j,b,c⟩).elim
    exact (missing f z N g).elim
  rintro ⟨m,v,w⟩
  exact (nominal f v (h _ v)).mpr w

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
