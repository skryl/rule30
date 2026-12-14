import Rule30.WatchRelayEffect

/-!
The initial AND can absorb the choice of absolute phase, so every
moving program and continuation fits the same two periodic tails.
An arbitrary earlier train can precede a one-cell intervention.
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store FeedRail
open Twelve.Guard (countFor distance rail returned deadline)

def leftSize (t : Nat) (ops : List Instruction) :=
  155*(t/10+3*countFor t+9+10*ops.length)

theorem expanded (ss : List Stage) (t : Nat) (ops : List Instruction)
    (h : t%10=0) : extent ss t ops=length ss+distance t+leftSize t ops := by
  rw [extent,endSpan,leftSize];omega

theorem aligned (ss : List Stage) (x i : Nat) (ops : List Instruction)
    (h : cost ss%10=0) (le : leftSize (cost ss) ops≤i) :
    full ss x ops (-↑i)=Control.ground 0 i := by
  have g := grounded ss ops
  rw [expanded _ _ _ h] at g
  rw [full,load,start,←shifts]
  exact FeedRail.aligned g le

namespace Prime

def choose (ss : List Stage) := 3+(3+3*(cost ss/2))%5

theorem valid (ss : List Stage) : 3≤choose ss := by unfold choose;omega

theorem timer (ss : List Stage) : elapsed (choose ss) ss%10=0 := by
  have a := (breadth ss).2
  unfold elapsed choose Gate.ready;omega

theorem aligned (ss : List Stage) (x i : Nat) (ops : List Instruction)
    (le : leftSize (elapsed (choose ss) ss) ops≤i) :
    full (choose ss) x ss ops (-↑i)=Control.ground 0 i := by
  have g := grounded (choose ss) ss ops
  rw [expanded _ _ _ (timer ss)] at g
  rw [full,load,start,←shifts]
  exact FeedRail.aligned g le

open Flip (stage atCell visit remaining Report)

theorem decisive {x k : Nat} {a b : Bool} (h : Gate.Data x a b) (l : 3≤k)
    (xs ys : List Stage) (n : Nat)
    (v : evaluate xs (a && b)=true) (cmds : ∀ s∈ys,s.bit=true) :
    let ss := xs++stage n::ys
    let z := load k x ss probe
    let t := elapsed k ss
    let u := Gate.ready k+cost xs
    let y := run z u
    let r := Watched.flip y (atCell t n ys)
    let d := deadline t-u
    let i : Int := ↑(Flip.offset t ys)+2
    y (atCell t n ys)=true ∧
    run y (stage n).duration i=false ∧ run r (stage n).duration i=true ∧
    Report y d (evaluate ys false) ∧ Report r d (!evaluate ys false) ∧
    (alarm.eventually r ↔ ¬alarm.eventually y) := by
  let ss := xs++stage n::ys
  let t := elapsed k ss
  obtain ⟨c,e⟩ := next h l ss (rail t probe)
  have m := (execute c xs (stage n::ys) (rail t probe)).1
  rw [v] at m
  have f : t=Gate.ready k+cost xs+remaining n ys := by
    unfold t elapsed ss;rw [Flip.sum,Nat.add_assoc];rfl
  have g : deadline t-(Gate.ready k+cost xs)=Flip.delay t (remaining n ys) := by
    unfold deadline Flip.delay;omega
  dsimp only
  rw [load,run_add,moved,e,Flip.present c xs ys n t,g]
  exact Flip.divergent (t:=t) m n ys (by omega) cmds

end Prime
end Rule30.Watched.Control.Fifteen.Relay
