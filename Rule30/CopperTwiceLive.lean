import Rule30.CopperTwiceSource

/-! Exhaustion and productivity on the two input branches. The
positive uses only generated blocks at all steps from step three.
The negative keeps generating one new block on each turn. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (plus state successor)
open Pulse (Word)

private def slot (m : Nat) (p : Bool) := if p then second m else first m

variable (m : Nat)

private theorem wash (p : Bool) (k : Nat) (w : Word) :
    let x := slot m p (zeros k++w)
    iterateSource CTS.next x (2*k)=slot m p w ∧
    ∀ i<2*k,clear (iterateSource CTS.next x i) := by
  induction k with
  | zero => exact ⟨rfl,by omega⟩
  | succ k ih =>
    have z : zeros (k+1)=false::false::zeros k := by
      rw [zeros,zeros,show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.replicate_succ]
    have y : iterateSource CTS.next (slot m p (false::false::(zeros k++w))) 2=
        slot m p (zeros k++w) := by
      cases p <;> simp [iterateSource,slot,second,first,CTS.initial,CTS.next,target,program]
    dsimp only
    rw [z,List.cons_append,List.cons_append,show 2*(k+1)=2+2*k by omega,plus,y]
    refine ⟨ih.1,?_⟩
    intro i l
    match i with
    | 0 =>
      cases p
      · exact frontClear ..
      exact zeroClear ..
    | 1 =>
      cases p
      · exact zeroClear ..
      have f : iterateSource CTS.next (slot m true (false::false::(zeros k++w))) 1=
          first m (false::(zeros k++w)) := by
        simp [iterateSource,slot,second,first,CTS.initial,CTS.next,target,program]
      rw [f]
      exact frontClear ..
    | i+2 =>
      rw [show i+2=2+i by omega,plus,y]
      exact ih.2 i (by omega)

theorem consume (u : Word) :
    iterateSource CTS.next (second m (block m++u)) (length m)=second m u := by
  have e : iterateSource CTS.next (second m (block m++u)) 2=second m (zeros m++u) := by
    simp [iterateSource,second,block,CTS.next,target,program]
  rw [length,plus,e]
  exact (wash m true m u).1

theorem drain : CTS.halted (current m true (3+(length m+length m))) := by
  rw [current,state,plus]
  change CTS.halted (iterateSource CTS.next (current m true 3) _)
  rw [twoWrites,show tail true++generated m=block m++block m from rfl,
    plus,consume,←List.append_nil (block m),consume]
  rfl

theorem round :
    let x := first m (generated m)
    iterateSource CTS.next x (length m)=x ∧
    ∀ i<length m,clear (iterateSource CTS.next x i) := by
  have z : iterateSource CTS.next (first m (generated m)) 2=
      first m (zeros m++generated m) := by
    simp [iterateSource,generated,second,first,block,CTS.initial,CTS.next,
      target,program,List.append_assoc]
  dsimp only
  rw [length,plus,z]
  refine ⟨(wash m false m (generated m)).1,?_⟩
  intro i h
  match i with
  | 0 => exact frontClear ..
  | 1 => exact zeroClear ..
  | i+2 =>
    rw [show i+2=2+i by omega,plus,z]
    exact (wash m false m (generated m)).2 i (by omega)

theorem productive (k : Nat) :
    current m false (4+length m*k)=first m (generated m) := by
  induction k with
  | zero => simpa using longTape m
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current m false (4+length m*k)) _=_
    rw [ih]
    exact (round m).1

theorem continuing (i : Nat) : clear (current m false i) := by
  by_cases l : i<3
  · exact before m false i l
  by_cases e : i=3
  · rw [e,twoWrites];exact zeroClear ..
  let r := (i-4)%length m
  let k := (i-4)/length m
  have h : r<length m := Nat.mod_lt _ (by unfold length;omega)
  have z : i=4+length m*k+r := by
    have a : r+length m*k=i-4 := Nat.mod_add_div ..
    omega
  rw [z,current,state,plus]
  change clear (iterateSource CTS.next (current m false (4+length m*k)) r)
  rw [productive]
  exact (round m).2 r h

theorem outcome (b : Bool) :
    (Halts CTS.next CTS.halted (first m (input b)) ↔ b=true) ∧
    (Halts CTS.next (target m).marked (first m (input b)) ↔ b=true) := by
  cases b
  · exact ⟨iff_of_false (fun ⟨i,h⟩ => (continuing m i).1 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (continuing m i).2 h) (by decide)⟩
  exact ⟨iff_of_true ⟨_,drain m⟩ rfl,iff_of_true ⟨_,generatedMark m⟩ rfl⟩

end Rule30.Copper.Twice
