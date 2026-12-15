import Rule30.ForwardEdgeTrip

/-!
One complete write. The chosen bit controls only the first
outbound trip. The second trip is fixed. Its marker release
and the new marker mode depend on two current literal readings.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data budget panel)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level scale date point)
open ForwardLocal (Fast now within less rate total inject)

def Write (d : Nat) (z : Edge) (v : Bool) (x : Desk) (t : Nat) (y : Edge) :=
  let a := now d x
  let b := now d (coast d x t)
  ∃ m r, Trip d z.port (rise z.mode) 2 (speed v) a m ∧
    Trip d z.port (rise z.mode+5) 1 (-23) m b ∧
    m<r ∧ now d y.port.pose<b ∧
    Turn d z.port (rise z.mode+depart (compare d z.port a m)) r y.port ∧
    y.mode=some (compare d z.port a m)

variable {p : Program} {O d n t u : Nat} {z y e : Edge} {w : Word}
  {x : Desk} {v : Bool} {Ready : Desk → Prop}

theorem Write.unique (f : Write d z v x t y) (g : Write d z v x u e) : t=u ∧ y=e := by
  obtain ⟨_,_,a,b,_,_,k,m⟩ := f
  obtain ⟨_,_,a',b',_,_,k',m'⟩ := g
  obtain rfl := a.unique a'
  have h := b.unique b'
  simp only [now,coast] at h
  refine ⟨inject d (by omega),?_⟩
  have i := (k.unique k').2
  have j := m.trans m'.symm
  cases y
  cases e
  exact (Edge.mk.injEq ..).mpr ⟨i,j⟩

theorem Write.forward (f : Write d z v x t y) : x.time<t := by
  obtain ⟨_,_,a,b,_⟩ := f
  have i := Nat.lt_trans a.forward b.forward
  by_cases l : t≤x.time
  · have := within d l
    simp only [now,coast] at i
    omega
  omega

theorem between (f : Fast O d Ready) (g : Ready x) (e : O+x.time=date n w) :
    16*budget d (scale n w)<budget d O+now d x ∧
      budget d O+now d x<20*budget d (scale n w) := by
  have k := ForwardBounce.point_depth true n w
  change O+x.time=point true n w at e
  rw [←e] at k
  have a := Nat.lt_of_lt_of_le (f.prompt g k) (within d (ForwardLocal.front_bound n w))
  rw [rate] at a
  change O+x.time=date n w at e
  have l := total d x O
  rw [e,ForwardBounce.date_stage,ForwardDuet.times,rate] at l
  have h := within d (ForwardBounce.stage_range n w).2
  have j := less d (ForwardBounce.stage_range n w).1
  rw [rate] at h
  omega

theorem arrives (s : Track p O z n w) (v : Bool)
    (i : 16*budget (data p).length (scale n w)<budget (data p).length O+t)
    (k : budget (data p).length O+t<20*budget (data p).length (scale n w))
    (l : u=t+gain v*budget (data p).length (scale n w)) :
    ∃ r y, Turn (data p).length z.port (rise z.mode+depart v) r y ∧
      Track p O ⟨y,some v⟩ n (w++[v]) ∧
      u<r ∧ now (data p).length y.pose<u+96*budget (data p).length (scale n w) := by
  obtain ⟨r,y,h,j,o⟩ := s.turn v
  have b := j.early
  rw [ForwardBounce.scale_put,rate] at b
  have m := total (data p).length y.pose O
  have x := At.date j
  simp only at x b
  rw [x,ForwardBounce.scale_put,rate,rate _ 8] at m
  refine ⟨r,y,h,j,?_⟩
  cases v <;> simp [factor,depart,gain] at l m o <;> omega

theorem Track.write (s : Track p O z n w) (f : Fast O (data p).length Ready)
    (g : Ready x) (a : O+x.time=date n w) (v : Bool) :
    ∃ t y, Write (data p).length z v x t y ∧ Track p O y n (w++[v]) ∧
      y.mode=some v ∧ O+t=date n (w++[v]) := by
  let d := (data p).length
  let m := x.time+gain v*scale n w
  let t := m+96*scale n w
  let b := now d (coast d x m)
  have k : b=now d x+gain v*budget d (scale n w) := by
    simp only [b,now,coast,m,ForwardDuet.times,rate d (gain v)];omega
  have l : now d (coast d x t)=b+96*budget d (scale n w) := by
    simp only [b,now,coast,t,ForwardDuet.times,rate d 96];omega
  have h : O+t=date n (w++[v]) := by
    rw [ForwardBounce.date_stage,ForwardBounce.scale_put,ForwardBounce.stage_put]
    rw [ForwardBounce.date_stage] at a
    unfold t m
    cases v <;> simp [gain,ForwardBounce.Digit] <;> omega
  obtain ⟨i,j⟩ := between f g a
  obtain ⟨q,o⟩ := s.trips v i j k l
  obtain ⟨r,y,u,e,n₁,z₁⟩ := arrives s v i j k
  have x' : compare d z.port (now d x) b=v := s.readback a v
  refine ⟨t,⟨y,some v⟩,⟨b,r,q,o,n₁,?_,?_,?_⟩,e,rfl,h⟩
  · rw [l];exact z₁
  · rw [x'];exact u
  rw [x']

theorem Track.updated (s : Track p O z n w) (f : Fast O (data p).length Ready)
    (g : Ready x) (a : O+x.time=date n w) (h : Write (data p).length z v x t y) :
    Track p O y n (w++[v]) ∧ y.mode=some v ∧
      ray y.port=(panel p).tap (level n w+4) ∧ ray y.port<ray z.port ∧
      O+t=date n (w++[v]) := by
  obtain ⟨_,_,i,j,k,l⟩ := s.write f g a v
  obtain ⟨rfl,rfl⟩ := i.unique h
  refine ⟨j,k,?_,?_,l⟩
  · rw [j.position,ForwardBounce.level_put]
  rw [j.position,s.position,ForwardBounce.level_put]
  exact (panel p).decreasing (by omega)

end Rule30.ForwardEdge
