import Rule30.MovingReelBloomDeck

/-!
The fixed site emits the exact next register for the thirteen-bit
program. For any other payload this is a prefix code for a sequence
of zero and payload operations. It is not that payload's literal bit string.
-/
namespace Rule30.MovingReel.Bloom
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (machine emit thin substitute)
open Gauge (heard)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Ballot (Marked)

def Tokens (P x y : Word) := ∃w,image w=x ∧ w.flatMap (emit P)=y

theorem functional {P x y z : Word} (p : Tokens P x y) (q : Tokens P x z) : y=z := by
  obtain ⟨u,f,rfl⟩ := p
  obtain ⟨v,g,rfl⟩ := q
  rw [injective (f.trans g.symm)]

variable {u v P : Word} {i h : Nat}

structure Sweep (u : Word) (h : Nat) (v : Word) : Prop where
  active : run (row u) (11*h)=bank v (rest u h)
  values : ∀i<(image (odd v)).length,
    (image (odd v))[i]?=some (out (row u) (h+i))
  alarm : heard (row u) (11*h+(ticksOut (odd v)+163)) (true∉odd v)
  returnOnHigh : true∈odd v →
    Marked (run (row u) (11*h+(ticksOut (odd v)+143))) (field (thin v) (rest u h))

theorem sweep (e : u.length%2^(h+1)=2^h)
    (p : (machine P).state (false,u) (h+1)=(true,v)) : Sweep u h v := by
  have d := arrival e
  rw [←Recast.current e p] at d
  have a : Safe (rest u h) := secure _ _ _
  refine ⟨d.1,?_,Gauge.heard.shift ?_ d.2,?_⟩
  · intro i l
    rw [out,Nat.mul_add,run_add,d.1]
    exact render (w:=odd v) (.inl rfl) (a.field (thin v)).check.clear l
  · rw [d.1];exact report v a
  intro g
  rw [run_add,d.1]
  exact (retained a g).1

theorem physical (e : u.length%2^(h+1)=2^h) :
    ∃v,(machine program).state (false,u) (h+1)=(true,v) ∧ Sweep u h v ∧
      (machine program).state (false,u) (h+2)=(decide (v.length%2=0),image (odd v)) := by
  obtain ⟨v,p,_⟩ := Ballot.sweep program e
  exact ⟨_,p,sweep e p,by rw [DoubleRelay.Bobbin.Weave.Machine.state,p,actual]⟩

theorem coded (e : u.length%2^(h+1)=2^h)
    (p : (machine P).state (false,u) (h+1)=(true,v)) :
    Sweep u h v ∧ Tokens P (image (odd v)) ((machine P).state (false,u) (h+2)).2 := by
  refine ⟨sweep e p,odd v,rfl,?_⟩
  rw [DoubleRelay.Bobbin.Weave.Machine.state,p,substitute]
  rfl

theorem both (s : Sweep u h v) (g : true∈odd v) :
    let z := run (row u) (11*h+(ticksOut (odd v)+143))
    (∀i<(image (thin v)).length,(image (thin v))[i]?=some (out z i)) ∧
    Marked (run z (ticksOut (thin v))) (rest u h) := by
  dsimp only
  rw [run_add,s.active]
  exact (retained (y:=rest u h) (secure _ _ _) g).2

theorem vetoAt (s : Sweep u h v) (g : true∉odd v) :
    let x := run (row u) (11*h+(ticksOut (odd v)+132))
    x 9=false ∧ Rotor.Front.Pair.Compass.Queue.Flare.first x 31 ∧
    Marked (run (Spark.altered x) 11) (field (thin v) (rest u h)) ∧ Quiet (Spark.altered x) := by
  dsimp only
  rw [run_add,s.active]
  exact erased (secure _ _ _) g

theorem emptyDark : ¬detector.eventually (row []) := by
  have a : row []=push false Gauge.base := by
    rw [row,List.length_nil,Nat.log2_zero];rfl
  rintro ⟨k,g⟩
  rw [a,Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires] at g
  by_cases h : k≤11
  · exact Ready.dark (b:=false) (y:=Gauge.base) (.inl rfl) h g
  rw [show k=11+(k-11) by omega,run_add,gap safe.clear] at g
  exact Gauge.safe _ g

end Rule30.MovingReel.Bloom
