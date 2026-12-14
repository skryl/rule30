import Rule30.CompassTurnObserve

/-!
Unbounded iteration. The stopping time of a command is the first
accepted candidate. Both decisions occur at arbitrarily large
addresses, with no choice of input horizon.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Ruler (frame)

theorem serial (u : Words) (m : Nat) :
    iterateSource next u m=state (iterateSource step u.rank m) := by
  induction m generalizing u with
  | zero => exact (Gray.atRank u).symm
  | succ m ih => rw [iterateSource,ih,advance];rfl

theorem increase (n m : Nat) : n+m≤iterateSource step n m := by
  induction m generalizing n with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have f := ih (step n)
    have u := progress n
    rw [iterateSource];omega

theorem pair {j : Nat} (p : 0<j) :
    (state (near j)).record j=true ∧ (state (near j)).record (j-1)=true := by
  have v : near j+1=2^j*(2*7+1) := by have := Nat.two_pow_pos j;unfold near;omega
  have a := (terms (close j).1).1
  rw [(HeadContact.split v).2.2.1] at a
  refine ⟨a,?_⟩
  rw [Gray.record,show j-1+1=j by omega,((Gray.bits v j).1 (by omega)).1,
    ((Gray.bits v (j-1)).1 (by omega)).1]
  simp [show j-1<j by omega]

theorem large {j limit : Nat} (p : 2*limit<j) :
    limit<(state (near j)).x ∧ limit<(state (near j)).y := by
  obtain ⟨a,b⟩ := pair (show 0<j by omega)
  rw [Gray.Words.record] at a b
  have g {x i : Nat} (h : limit≤i) (u : x.testBit i=true) : limit<x := by
    have t : i<2^i := Nat.lt_two_pow_self
    by_cases v : x<2^i
    · rw [Nat.testBit_lt_two_pow v] at u
      contradiction
    omega
  by_cases l : j%2=0
  · rw [if_pos l] at a
    rw [if_neg (show (j-1)%2≠0 by omega)] at b
    exact ⟨g (by omega) a,g (by omega) b⟩
  rw [if_neg l] at a
  rw [if_pos (show (j-1)%2=0 by omega)] at b
  exact ⟨g (by omega) b,g (by omega) a⟩

namespace Panel
variable (q : Panel)

def elapsed (n : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => q.cost (q.installed n) n + elapsed (step n) m

theorem simulation (n m : Nat) :
    let y := iterateSource step n m
    m≤q.elapsed n m ∧ q.opening n+q.elapsed n m=q.opening y ∧
      frame (q.installed n) (q.elapsed n m)=q.installed y := by
  induction m generalizing n with
  | zero => exact ⟨Nat.zero_le _,rfl,Ruler.origin _⟩
  | succ m ih =>
    have e := (q.observed (rfl : index n=_)).2.2
    have h := q.earlier (Nat.le_of_lt (progress n))
    obtain ⟨p,f⟩ := q.transition n
    obtain ⟨a,b,c⟩ := ih (step n)
    dsimp only at *
    rw [elapsed,iterateSource,Ruler.add,f,c]
    exact ⟨by omega,by omega,rfl⟩

theorem unbounded (n limit : Nat) :
    ∃ j f g, limit<j ∧ limit<q.elapsed n f ∧ q.elapsed n f<q.elapsed n g ∧
      iterateSource step n f=top j ∧ iterateSource step n g=near j ∧
      q.reject (q.installed (top j)) (top j) j 0=true ∧
      q.reject (q.installed (near j)) (near j) j 0=false ∧
      target (top j)=j+1 ∧ target (near j)=j ∧
      limit<(state (near j)).x ∧ limit<(state (near j)).y := by
  obtain ⟨j,h,u,v,w,_⟩ := both n (2*limit+n+1)
  obtain ⟨g,b⟩ := (u.thenHit v).thenHit w
  obtain ⟨f,a⟩ := u
  have e := (q.simulation n f).2.1
  have d := (q.simulation n g).2.1
  rw [a] at e
  rw [b] at d
  have p : j<2^j := Nat.lt_two_pow_self
  have s := q.earlier (show n≤top j by unfold top;omega)
  have t := q.earlier (show top j≤near j by unfold top near;omega)
  have k := crest j
  have l := close j
  have r : n+limit<top j := by unfold top;omega
  have z : top j<near j := by unfold top near;omega
  refine ⟨j,f,g,by omega,by omega,by omega,a,b,?_,?_,k.2.2.2,l.2.2.2,large (by omega)⟩
  · rw [q.check k.1];exact (q.gate k.1 0).trans k.2.1
  rw [q.check l.1];exact (q.gate l.1 0).trans l.2.1

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
