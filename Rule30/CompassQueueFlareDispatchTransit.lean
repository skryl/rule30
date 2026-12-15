import Rule30.CompassQueueFlareDispatchPayload

/-! The other tape is still carrying out a later ordinary write at
the common contact, and continues to write on every second command.
No negative trajectory needs an invented launch at the deadline. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Pulse (Word)

variable (u : Word)

theorem normalReady :
    stateAt u false (stepNo u)=ready0 (pair (weight u+1)) ∧
    stateAt u false (stepNo u+1)=ready1 (false::pair (weight u+1)) := by
  rw [show stepNo u=2*(u.length+1) by unfold stepNo writer;omega]
  exact cycle u 1

theorem normalResult : reduced u=false::pair (weight u+1) := by
  rw [reduced,tail,List.cons_append,pairRight]

theorem moreData :
    Binary.body (result u)=Binary.body (reduced u)+2^(tail u).length*4 := by
  rw [result,reduced,Binary.appended,Binary.appended,
    show Binary.body normal=4 by decide,show Binary.body alarm=8 by decide]
  omega

theorem space :
    2^(tail u).length*4<Binary.body (reduced u)+2 := by
  have h := (Binary.bounds (reduced u)).1
  rw [reduced,List.length_append,show normal.length=2 by decide,Nat.pow_add] at h
  unfold reduced
  omega

theorem inside :
    Binary.age (stepNo u) (pair (weight u+1)) <
      Binary.age (stepNo u) (result u)+2^stepNo u ∧
    Binary.age (stepNo u) (result u)+2^stepNo u <
      Binary.age (stepNo u+1) (false::pair (weight u+1)) := by
  have hb : Binary.body (reduced u)=1+2*Binary.body (pair (weight u+1)) := by
    rw [normalResult,Binary.body]
    rfl
  have h := moreData u
  have z := space u
  rw [Binary.age,Binary.age,Binary.age,Nat.pow_succ,Nat.mul_assoc,
    ←Nat.mul_succ,←normalResult]
  constructor <;> apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _) <;> omega

theorem carrying :
    tick u false (stepNo u)<due u ∧ due u<tick u false (stepNo u+1) := by
  have v := inside u
  have z := writtenAge u
  have ht : 0<horizon u := Nat.lt_of_le_of_lt (Nat.zero_le _) (liveDelay u)
  have a : (stateAt u false (stepNo u)).tape=pair (weight u+1) := by
    rw [(normalReady u).1];rfl
  have b : (stateAt u false (stepNo u+1)).tape=false::pair (weight u+1) := by
    rw [(normalReady u).2];rfl
  unfold stateAt at a b
  rw [tick,tick,Binary.elapsed,Binary.elapsed,gap,a,b,due]
  omega

theorem productive (i : Nat) :
    let j := 2*(u.length+i)
    stateAt u false j=ready0 (true::tail u) ∧
    stateAt u false (j+1)=ready1 (tail u++normal) ∧
    tick u false j<tick u false (j+1) ∧
    Binary.parse (watch u false) 5 (Ruler.frame (row u false) (tick u false j))
      j (true::tail u)=true := by
  let j := 2*(u.length+i)
  obtain ⟨g,r,h,_,z,_⟩ := command u false j (by simp)
  have a : stateAt u false j=ready0 (true::tail u) := (cycle u i).1
  rw [a] at g
  refine ⟨a,?_,by dsimp only [j] at *;omega,g⟩
  rw [(cycle u i).2,←normalResult]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
