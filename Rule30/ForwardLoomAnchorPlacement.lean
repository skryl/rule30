import Rule30.ForwardLoomAnchorBoard

/-! Relate the literal shifts to the physical moving frame. -/
namespace Rule30.ForwardLoom.Anchor
open HiddenTile
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Toll (period plan)

def amount (d : Nat) (u v : Toll.Bits) := period*launch 0 (Sieve.raw d u v true)

theorem view_frame (x : Row) (i : Int) (n : Nat) :
    frame (Fir.view x i) n=Fir.view (frame x n) i := by
  funext j
  rw [frame,Fir.view_run,Fir.view,Fir.view,frame,Int.add_assoc]

variable {d : Nat} {u v : Toll.Bits} (h : Sieve.Fits d u v) (b : Bool)

include h in
theorem schedule : amount d u v+Sieve.time d u v=horizon d := by
  change period*launch 0 (Sieve.raw d u v true)+period*Sieve.age d u v=period*Sieve.rank d
  rw [←Nat.mul_add,Sieve.arrival h]

theorem origin : (plan h b).r.tap-↑(plan h b).t=cut d := by
  have e := Toll.atRay h b
  have z : (plan h b).site=Elm.site (Toll.date d) := congrArg Elm.site (Toll.atDate h b)
  rw [Toll.Port.ray,Toll.Port.point] at e
  unfold cut
  omega

theorem output : (plan h b).r.lower-↑(plan h b).t=port d-↑(Toll.clock d) := by
  have e := Toll.atJoin h b
  rw [Toll.Port.join] at e
  rw [Toll.Relay.lower,show (plan h b).r.out=port d from rfl]
  omega

theorem shiftedStock : frame (stock d b) (amount d u v)=(plan h b).feed := by
  have z : (plan h b).q.tap (plan h b).k=(Sieve.basis d).tap (Sieve.address d+1) :=
    Focus.location _ _ _
  have f : (plan h b).q.x=(Sieve.basis d).row (launch 0 (Sieve.raw d u v b)) := by
    dsimp only [plan,Sieve.offered,Focus.age]
  have e : phase d b+launch 0 (Sieve.raw d u v true)=launch 0 (Sieve.raw d u v b) := by
    cases b
    · rw [Sieve.difference h,Nat.add_comm];rfl
    exact Nat.zero_add _
  rw [stock,view_frame,Toll.Port.feed,origin,z,f,←e,(Sieve.basis d).add]
  rfl

private theorem above (p : Toll.Port) (i : Int) (l : p.r.tap-↑p.t≤i) : p.feed i=p.base i := by
  have e := p.prepared.2 0 (by omega) i (by omega)
  exact e.symm

theorem upper : ∀ i≥cut d,east d u v b i=(plan h b).base i := by
  intro i hi
  have z : ∀ i≥cut d,wire d u v b i=stock d b i :=
    fun i hi => (mounted _ _ _ _).1 _ (by omega)
  rw [east,advanced,show period*launch 0 (Sieve.raw d u v true)=amount d u v from rfl,
    Ruler.same z _ _ hi,shiftedStock h b]
  have e := origin h b
  exact above _ _ (by omega)

theorem fixed : frame (east d u v b) (plan h b).t=frame (wire d u v b) (horizon d) := by
  rw [east,advanced,←Ruler.add,←schedule h];rfl

end Rule30.ForwardLoom.Anchor
