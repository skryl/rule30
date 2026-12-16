import Rule30.CompassGrowthCounterRacePairTagShiftPayloadQueue

/-!
After all original pairs the FIFO contains the entire freshly
generated payload. Its width stays constant on a marked input.
On an unmarked input it decreases by one every other group.
In both cases every variable item is actually popped.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Tag

def remaining (n : Nat) (b : Bool) (i : Nat) :=
  if b then block n else block n-i/2

def finalGroup (n m : Nat) := 2*count n m+2*block n
def openGroup (n m : Nat) (b : Bool) (g : Nat) := b=true ∨ g<finalGroup n m

variable {n m j i g : Nat} {v : Stream} {b : Bool}

theorem intake_next (a : room n m) (v : Stream)
    (h : b=true ∨ i<2*block n) :
    let w := series m v i (remaining n b i)
    let u := series m v (i+1) (remaining n b (i+1))
    after (cfg (2*count n m+i) (pack b w)) 6 =
      cfg (2*count n m+(i+1)) (pack b u) := by
  have f : 0<remaining n b i := by
    unfold room at a;cases b <;> simp [remaining] at h ⊢ <;> omega
  have r : 2*m<i+remaining n b i := by
    unfold room at a;cases b <;> simp [remaining] at h ⊢ <;> omega
  dsimp only
  rw [show remaining n b i=remaining n b i-1+1 by omega,series,consume,drip,←Nat.add_assoc]
  split
  · rename_i s
    simp only [Bool.or_eq_true,decide_eq_true_eq] at s
    have t : remaining n b (i+1)=remaining n b i := by
      cases b <;> simp [remaining] at h s ⊢ <;> omega
    rw [t,show remaining n b i=remaining n b i-1+1 by omega,
      show remaining n b i-1+1-1=remaining n b i-1 by omega,
      last m v (i+1),right _ _ (by omega)]
    rfl
  rename_i s
  simp only [Bool.or_eq_true,decide_eq_true_eq] at s
  have t : remaining n b (i+1)=remaining n b i-1 := by
    cases b <;> simp [remaining] at h s ⊢ <;> omega
  rw [List.append_nil,t]

theorem intake (a : room n m) (v : Stream) (h : b=true ∨ i≤2*block n) :
    state n m b v (2*count n m+i) =
      cfg (2*count n m+i) (pack b (series m v i (remaining n b i))) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,generated a,show remaining n b 0=block n by cases b <;> rfl]
  | succ i ih =>
    rw [←Nat.add_assoc,advance,ih (h.imp_right (by omega)),Nat.add_assoc]
    exact intake_next a v (h.imp_right (by omega))

theorem post (a : room n m) (v : Stream) (h : b=true ∨ i<2*block n) :
    ∃w,state n m b v (2*count n m+i)=
      cfg (2*count n m+i) (showX b (value m v i)++w) := by
  have f : 0<remaining n b i := by
    unfold room at a;cases b <;> simp [remaining] at h ⊢ <;> omega
  rw [intake a v (h.imp_right (by omega)),show remaining n b i=remaining n b i-1+1 by omega,series,front]
  exact ⟨_,rfl⟩

theorem empty (a : room n m) (v : Stream) :
    state n m false v (finalGroup n m)=cfg (finalGroup n m) [] := by
  rw [finalGroup,intake a v (.inr (Nat.le_refl _)),
    show remaining n false (2*block n)=0 by simp [remaining],series]
  rfl

theorem returns (a : room n m) (l : j≤m) (b : Bool) (v : Stream) :
    let k := 2*count n m+2*j
    (source (input n m b v) (6*k+(if b then 3 else 2))).tape.head?=some (v j) := by
  have p : 2*j<2*block n := by unfold room at a;omega
  obtain ⟨w,h⟩ := post (b:=b) a v (.inr p)
  have g : value m v (2*j)=v j := by
    rw [value,offer,if_pos (by omega),show (2*j-0)/2=j by omega];rfl
  rw [state,source,g] at h
  dsimp only
  rw [source,plus,h,readBit _ _ _ (by rw [width];split <;> decide)]
  cases b <;> rfl

end Tag

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
