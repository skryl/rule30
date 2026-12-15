import Rule30.ForwardLoomSparkShortSimulation

/-! All silent source orbits in this promise eventually have the
same live cycle, including unboundedly many writes. The first time
back at the distinguished four-cell queue may vary. -/
namespace Rule30.ForwardLoom.Spark.Source.Short
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Column.Heartbeat (pulse breaks lost)
open Two.Feedback.Five.Watch
open SparseTag.Tide (Near.trim Near.slide Near.due Near.saved)
open SparseTag.Tide
open Focus.Path (state live)
set_option maxRecDepth 5000

def loopState := cfg 0 (tape 1 1)

theorem arrive (p m n : Nat) (h : Safe p m n) :
    ∃u,u≤8*(m+n-2) ∧ atStep (cfg p (tape m n)) u=loopState := by
  generalize a : m+n=k
  induction k using Nat.strongRecOn generalizing p m n with
  | ind k ih =>
    have z := positive p m n h
    by_cases b : k≤2
    · have c : m=1 ∧ n=1 ∧ p%2=0 := by unfold Safe at h;omega
      refine ⟨0,by omega,?_⟩
      rw [c.1,c.2.1,same (q:=0) (by omega)]
      rfl
    have g : 2*(count p true m+count (p+m) false n)≤k+2 := by
      simp only [count,extra,ite_true,Bool.false_eq_true,ite_false];omega
    obtain ⟨i,l,e⟩ := ih _ (show count p true m+count (p+m) false n<k by omega)
      _ _ _ (keep _ _ _ h) rfl
    exact ⟨2*(m+n)+i,by omega,by rw [add,pass,e]⟩

theorem writesForever (u : Nat) :
    atStep loopState (4*u)=loopState := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.mul_succ,add,ih]
    rfl

theorem productive (n : Nat) {j : Nat} (l : j<n+1) :
    let w := input n j
    (∀t,run (device.row w) t 2=pulse t) ∧
      ∃u,u≤8*(6*(n+1)-2) ∧ ∀q,state program w (u+4*q)=loopState := by
  refine ⟨silence n l,?_⟩
  have f : Safe 0 (countU n j) (countV n j) := by
    unfold Safe countU countV;omega
  obtain ⟨u,g,b⟩ := arrive _ _ _ f
  refine ⟨u,by unfold countU countV at g;omega,?_⟩
  intro q
  change atStep (cfg 0 (tape (countU n j) (countV n j))) (u+4*q)=_
  rw [add,b,writesForever]

theorem loop :
    loopState.tape=[true,false,false,true] ∧
    (atStep loopState 1).tape=[false,false,true,true,false] ∧
    (atStep loopState 2).tape=[false,true,true,false] ∧
    (atStep loopState 3).tape=[true,true,false] ∧
    (atStep loopState 4).tape=[true,false,false,true] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Spark.Source.Short
