import Rule30.CompassGrowthCounterRaceGridResult

/-!
A local alternative in a late quotient pass of Grid.
Only a finite western margin around the inserted wave is
needed. Its size shrinks by one at every ordinary tick, down
to the four sites of the detector at its first report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Rebound (Front scan pin)
open Stop (detector)

def Edge (m t : Nat) := (-2:Int)+↑t-↑(Rebound.limit m)
def Shadow (m t : Nat) (z : Row) :=
  t≤Rebound.limit m ∧ ∃w,Front m t w ∧ ∀j,Edge m t≤j → z j=w j

variable {m t k i : Nat} {z : Row}

theorem Shadow.time (a : Shadow m t z) : t≤Rebound.limit m := a.1

theorem Shadow.after (a : Shadow m t z) (h : t+k≤Rebound.limit m) :
    Shadow m (t+k) (run z k) := by
  obtain ⟨_,w,g,r⟩ := a
  refine ⟨h,run w k,g.after k,?_⟩
  intro j l
  exact light_cone (fun u e _ => r u (by unfold Edge at *;omega))

theorem Shadow.carry (a : Shadow m t z) {u : Nat} (e : t+k=u) (h : u≤Rebound.limit m) :
    Shadow m u (run z k) := by
  subst u
  exact a.after h

theorem Shadow.alarm (a : Shadow m t z) :
    detector.fires (run z (Rebound.limit m-t)) ∧ ∀k<Rebound.limit m-t,¬detector.fires (run z k) := by
  obtain ⟨u,w,g,h⟩ := a
  have e (k : Nat) (l : k≤Rebound.limit m-t) :
      detector.fires (run z k) ↔ detector.fires (run w k) := by
    have p (j : Int) (r : -2≤j) : run z k j=run w k j :=
      light_cone (fun i b _ => h i (by unfold Edge;omega))
    rw [Stop.fires,Stop.fires,Queue.Flare.lit,Queue.Flare.lit,
      p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide)]
  obtain ⟨r,d⟩ := g.alarm u
  exact ⟨(e _ (Nat.le_refl _)).mpr r,fun k l f => d _ l ((e k (by omega)).mp f)⟩

theorem Shadow.safe (a : Shadow m t z) (h : t+k≤Rebound.limit m) :
    ∀i<k,¬detector.fires (run z i) := fun i l => a.alarm.2 i (by omega)

theorem Shadow.signal (a : Shadow m t z) : detector.eventually z :=
  ⟨_,a.alarm.1⟩

theorem Shadow.shrink (a : Shadow m (Rebound.next m+t) z) : Shadow (m/3) t z := by
  obtain ⟨h,w,g,r⟩ := a
  exact ⟨by unfold Rebound.next Rebound.limit at *;omega,w,g.shrink,
    fun j l => r j (by unfold Edge Rebound.next Rebound.limit at *;omega)⟩

theorem Shadow.first (a : Shadow m 25 z) (h : 0<m) : z 2=true := by
  obtain ⟨p,w,g,r⟩ := a
  rw [r _ (by unfold Edge;omega),g.first,decide_eq_true (Nat.ne_of_gt h)]

theorem Shadow.test (a : Shadow m (scan i) z) (l : i≤m) :
    z (Grid.spot 0 i+29)=decide (i=m) := by
  obtain ⟨p,w,g,r⟩ := a
  rw [Grid.spot,Int.add_assoc,Rebound.outPin,show Grid.east 0=0 by rfl,
    Int.zero_add,r _ (by unfold Edge pin;omega)]
  exact g.test l

theorem Shadow.written (a : Shadow m (scan i) z) (l : i<m) :
    run z 1 (Grid.spot 0 i+1+29)=true := by
  obtain ⟨p,w,g,r⟩ := a
  have e : Grid.spot 0 i+1+29=pin i+1 := by
    rw [Grid.spot,show Grid.east 0=0 by rfl,Int.zero_add,Rebound.outNext]
  rw [e,light_cone (x:=z) (y:=w) (t:=1) (i:=pin i+1)
    (fun j h _ => r j (by unfold Edge pin at *;omega))]
  exact (g.paid l).1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
