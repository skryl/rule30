import Rule30.CompassQueueFlareGrowthPass

/-! The negative branch grows forever. Every four source commands
add a net pair of symbols and include a six-symbol write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state plus)

def extra (d : Nat) := rounds d-(2^d+1)
def unmarked (d : Nat) := false::pairs (3*2^d+extra d+1)
def writeAt (d r : Nat) := 4*(2^d+1)+4*r

theorem count (d m : Nat) :
    visits d m+2^(d+1)*m=3^(d+1)*m+d+1 := by
  induction d generalizing m with
  | zero => rw [visits];omega
  | succ d ih =>
    have z := ih (3*m)
    rw [Nat.mul_left_comm (2^(d+1)),Nat.mul_left_comm (3^(d+1))] at z
    rw [visits,show 2^(d+1+1)=2*2^(d+1) from Nat.pow_succ',
      show 3^(d+1+1)=3*3^(d+1) from Nat.pow_succ',
      Nat.mul_assoc 2,Nat.mul_assoc 3]
    omega

theorem formula (d : Nat) : steps d+4*2^(d+1)=6*3^(d+1)+4*d+5 := by
  have e := count d 1
  have g := odd d
  rw [Nat.mul_one,Nat.mul_one,show 3^(d+1)=3*3^d from Nat.pow_succ'] at e
  rw [steps,rounds,show 3^(d+1)=3*3^d from Nat.pow_succ']
  unfold active at *
  omega

theorem addOne (n : Nat) (h : 2≤n) :
    Route (pairs n) 4 (begin (pairs (n+1))) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  have e := round true (pairs k)
  rw [more] at e
  exact e

theorem grow (n r : Nat) (h : 2≤n) :
    Route (pairs n) (4*r) (begin (pairs (n+r))) := by
  induction r with
  | zero => simp [Route,atStep,state,iterateSource,begin]
  | succ r ih =>
    rw [Nat.mul_succ,←Nat.add_assoc n]
    exact ih.then (addOne _ (by omega))

theorem progress (d r : Nat) :
    Route (input d false) (writeAt d r) (begin (pairs (3*2^d+r))) := by
  have e := generation false (2^d) false
  rw [show saved false=[] from rfl,List.append_nil] at e
  exact e.then (grow _ _ (by have := Nat.two_pow_pos d;omega))

theorem growing (d r : Nat) :
    let s := atStep (input d false) (writeAt d r)
    s.tape.length=2*(3*2^d+r) ∧ Writes s := by
  dsimp only
  rw [(progress d r).1]
  refine ⟨pairLength _,?_,rfl⟩
  obtain ⟨n,e⟩ : ∃ n,3*2^d+r=n+1 := ⟨3*2^d+r-1,by have := Nat.two_pow_pos d;omega⟩
  rw [e]
  rfl

theorem endless (d i : Nat) : Active (atStep (input d false) i) :=
  (progress d (i+1)).2 i (by unfold writeAt;omega)

theorem threeMore (n : Nat) (h : 2≤n) :
    Route (pairs n) 3 (terminal (false::pairs (n+1))) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  have e := three true (false::pairs k)
  rw [List.cons_append,more] at e
  exact e

theorem negative (d : Nat) :
    Route (input d false) (steps d) (terminal (unmarked d)) := by
  rw [show steps d=writeAt d (extra d)+3 by
    have g := starts d
    unfold steps writeAt extra;omega]
  exact (progress ..).then (threeMore _ (by have := Nat.two_pow_pos d;omega))

def finished (d : Nat) (b : Bool) := if b then reported d else unmarked d

theorem route (d : Nat) (b : Bool) :
    Route (input d b) (steps d) (terminal (finished d b)) := by
  cases b
  · exact negative d
  exact positive d

theorem promoted (d : Nat) (b : Bool) :
    target.marked (atStep (input d b) (steps d)) ↔ b=true := by
  rw [(route d b).1]
  cases b
  · exact ⟨fun v => (by cases v.2),fun h => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
