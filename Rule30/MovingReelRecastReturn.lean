import Rule30.MovingReelRecastRead

/-!
A single on-orbit handoff of an entire generated Track word,
including a veto test that exposes the same return on a low winner.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (machine)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Ballot (Code seed Marked Pins sample address)

def port (u : Word) (r h : Nat) := run (row u r) (143*(h+1))
def contact (u : Word) (r h : Nat) := output (row u r) h

structure Active (u : Word) (r h : Nat) (v : Word) (b : Bool) : Prop where
  loaded : u[address r h]?=some b
  flag : contact u r h 5=true
  value : contact u r h 3=b
  alarm : Gauge.heard (row u r) (143*h+163) (b=false)
  returns : b=true → Stores (port u r h) v (rest u r h)
  veto : b=false → contact u r h 9=false ∧ first (contact u r h) 31 ∧
    Stores (run (Spark.altered (contact u r h)) 11) v (rest u r h) ∧
    ∀t,¬lit (run (Spark.altered (contact u r h)) t)

variable {u v P : Word} {r h i : Nat} {b : Bool}

theorem active (e : u.length%2^(h+1)=2^h) (p : v=lane u h) (g : v[r]?=some b) :
    Active u r h v b := by
  rw [p,atLane] at g
  have s : sample u r h=b := by rw [sample,g];rfl
  let t := record v++rest u r h
  have m : row u r=seed (List.replicate h none++some b::t) := by
    rw [row,next _ e,s,←p]
  have a := Ballot.result h b t
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [contact,output,m,run_add];exact a.2.1.1
  · rw [contact,output,m,run_add];exact a.2.1.2
  · rw [m];exact a.2.2
  · intro x
    rw [port,m,x,Nat.mul_succ,run_add,(Ballot.reach _ _).1]
    exact Ballot.set (Ballot.clear t)
  intro x
  rw [contact,output,m,x]
  exact (Ballot.veto h t).2

theorem current (e : u.length%2^(h+1)=2^h)
    (p : (machine P).state (false,u) (h+1)=(true,v)) : v=lane u h := by
  obtain ⟨v',g,f⟩ := Ballot.sweep P e
  rw [p] at g
  apply List.ext_getElem?
  intro i
  rw [(Prod.mk.inj g).2,f,atLane]

theorem receive (e : u.length%2^(h+1)=2^h)
    (p : (machine P).state (false,u) (h+1)=(true,v)) (g : v[r]?=some b) :
    Active u r h v b := active e (current e p) g

theorem retained (f : Active u r h v true) (g : v[i]?=some b) :
    let z := run (row u r) (143*(h+1+i))
    z 9=true ∧ run z 132 5=true ∧ run z 132 3=b ∧
      Stores (run z 143) (v.drop (i+1)) (rest u r h) := by
  have l : i<v.length := by
    apply Nat.lt_of_not_ge;intro a
    rw [List.getElem?_eq_none a] at g;contradiction
  have m := (f.returns rfl).rest (Nat.le_of_lt l)
  rw [List.getElem?_eq_getElem l] at g
  rw [List.drop_eq_getElem_cons l,Option.some.inj g] at m
  dsimp only
  rw [Nat.mul_add 143 (h+1) i,run_add]
  exact ⟨m.pop.1,m.pop.2.1.1,m.pop.2.1.2,m.pop.2.2⟩

end Rule30.MovingReel.Recast
