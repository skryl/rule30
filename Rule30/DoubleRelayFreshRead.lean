import Rule30.DoubleRelayFreshPhysical

/-!
The same two physical digits are written, retained and finally
used as the heads controlling two different appendants. At each
older crossing the intervening bit is read by a reversible XOR.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (writeTime returnTime)

theorem firstPin {x : Row} {n : Nat} {z : Bits} (h : panel x n=z) : raw x n=z.1 := by
  rw [←h,panel,pins,raw]

def older (s : Supply) (k j : Nat) (x : Row) :=
  raw x (cross s k j 0) ^^ raw x (cross s k j 1)
def held (s : Supply) (k p : Nat) := index s k (4*p+6)

theorem writes (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let y := spin z k
    panel x (index s k 0)=y ∧
      panel x (index s k 1)=invert true y ∧
      panel x (index s k 2)=y ∧
      panel x (index s k 3)=swap y ∧
      panel x (index s k 4)=invert true (swap y) ∧
      panel x (index s k 5)=swap y := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply pairAt <;> rw [atFront _ _ _ _ (by decide)] <;> rfl

theorem controls (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let y := spin z k
    panel x (reuse s k 0)=y ∧
      panel x (reuse s k 1)=swap y ∧
      Pent.read (run x (returnTime (reuse s k 0)))=pack y ∧
      Pent.read (run x (returnTime (reuse s k 1)))=pack (swap y) := by
  have a : result s z (reuse s k 0)=pack (spin z k) := atReuse _ _ _ _ (by decide)
  have b : result s z (reuse s k 1)=pack (swap (spin z k)) := atReuse _ _ _ _ (by decide)
  exact ⟨pairAt a,pairAt b,(received _ _ _).trans a,(received _ _ _).trans b⟩

theorem crossed (s : Supply) (z : Bits) (k j : Nat) (l : j<s.later.length) :
    let x := input s z
    let y := spin z k
    let c := bit (old s k) j
    panel x (cross s k j 0)=y ∧
      panel x (cross s k j 1)=invert c y ∧
      panel x (cross s k j 2)=y ∧
      panel x (cross s k j 3)=swap y ∧
      older s k j x=c := by
  have a : panel (input s z) (cross s k j 0)=spin z k :=
    pairAt (atCross s z k j 0 l (by decide))
  have b : panel (input s z) (cross s k j 1)=invert (bit (old s k) j) (spin z k) :=
    pairAt (atCross s z k j 1 l (by decide))
  refine ⟨a,b,pairAt (atCross s z k j 2 l (by decide)),
    pairAt (atCross s z k j 3 l (by decide)),?_⟩
  rw [older,firstPin a,firstPin b]
  simp [invert]

theorem retained (s : Supply) (z : Bits) (k p : Nat) (l : p≤s.later.length) :
    result s z (held s k p)=pack (spin z k) := by
  by_cases e : p<s.later.length
  · exact atCross _ _ _ _ 0 e (by decide)
  rw [held,atTime _ _ _ _ (by unfold turns;omega),show p=(old s k).length by
    rw [old_length];omega,ready]

theorem pendingWord (s : Supply) (z : Bits) (k p : Nat) (l : p≤s.later.length) :
    let y := panel (input s z) (held s k p)
    (here s z k (p+4)).tape=(old s k).drop p++[true,y.1,y.2] := by
  dsimp only
  rw [pairAt (retained s z k p l)]
  exact delayed _ _ _ _ l

theorem fifoInput (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let a := raw x (index s k 2)
    let b := raw x (index s k 5)
    (here s z k 2).tape=(rail (spin z k).2++(old s k++[true]))++[a] ∧
    (here s z k 4).tape=(old s k++[true])++[a,b] ∧
    (here s z k (s.later.length+5)).tape=[a,b,true] ∧
    raw x (reuse s k 0)=a ∧ raw x (reuse s k 1)=b := by
  have e := writes s z k
  have g := controls s z k
  have a : raw (input s z) (index s k 2)=(spin z k).1 := firstPin e.2.2.1
  have b : raw (input s z) (index s k 5)=(spin z k).2 := firstPin e.2.2.2.2.2
  dsimp only
  rw [a,b]
  refine ⟨?_,?_,?_,firstPin g.1,firstPin g.2.1⟩
  · exact (generated (old s k) (spin z k)).1
  · change queue _ _ _ 4=_
    rw [young _ _ _ _ (by decide)]
    exact (generated (old s k) (spin z k)).2
  exact (entrance (old s k) s.later (spin z k) 0 (by decide)).1

theorem fifoUse (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let y := (raw x (index s k 2),raw x (index s k 5))
    (here s z k (s.later.length+7)).tape=true::waiting y ∧
      (here s z k (s.later.length+8)).tape=payload y := by
  have e := writes s z k
  have a : raw (input s z) (index s k 2)=(spin z k).1 := firstPin e.2.2.1
  have b : raw (input s z) (index s k 5)=(spin z k).2 := firstPin e.2.2.2.2.2
  dsimp only
  rw [a,b]
  exact ⟨(entrance (old s k) s.later (spin z k) 2 (by decide)).1,
    (transfer (old s k) s.later (spin z k) 0).1.trans (bodyStart _ _)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
