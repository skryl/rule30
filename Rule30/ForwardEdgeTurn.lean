import Rule30.ForwardEdgePulse

/-!
At a designated pulse the current 01 pair moves left. The first
departure determines the new marker, all on the unmodified row.
Earlier pulses leave the marker on its original moving ray.
-/
namespace Rule30.ForwardEdge
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data panel budget code launch)
open CTS (Program)
open ForwardDelay (view)
open ForwardPulse (rail)
open ForwardBounce (AtLevel)
open ForwardLocal (Locate now lag left)

def Turn (d : Nat) (z : Port) (n r : Nat) (y : Port) :=
  ∃ u, Pulse d z n u ∧ now d z.pose+budget d u=r ∧
    y.pose.time=z.pose.time+u ∧
    Locate z.pose.lag (frame z.pose.scene (budget d u)) y.pose.lag y.pose.scene y.lower

variable {d j k O n r s T U : Nat} {p : Program} {z y v : Port}

theorem Turn.unique (h : Turn d z n r y) (g : Turn d z n s v) : r=s ∧ y=v := by
  obtain ⟨_,a,rfl,b,c⟩ := h
  obtain ⟨_,a',rfl,b',c'⟩ := g
  obtain rfl := a.unique a'
  obtain ⟨i,j,k⟩ := c.unique c'
  cases y with
  | mk yd _ =>
    cases v with
    | mk vd _ =>
      cases yd
      cases vd
      simp_all

theorem Turn.duration (g : Turn d z n r y) :
    Signal d z n r ∧ now d y.pose=r+(y.pose.lag-z.pose.lag) := by
  obtain ⟨u,a,rfl,b,c⟩ := g
  have := c.count
  refine ⟨⟨_,a,rfl⟩,?_⟩
  rw [now,now,b,ForwardDuet.times];omega

def face (p : Program) (O t j : Nat) : Port :=
  let c : ForwardTandem.Cursor := ⟨t,(panel p).tap j⟩
  ⟨⟨t,ForwardLocal.contact (film p O) c,lag c⟩,left c⟩

theorem face_at {t : Nat} (date : O+t=T) (h : AtLevel T j) :
    At p O (face p O t j) j T := by
  subst T
  exact ⟨rfl,h,rfl,rfl,rfl⟩

theorem At.turn (f : At p O z j T) (n : Nat) (e : T+(2*n+1)*2^j=U)
    (h : j<k) (a : AtLevel U k) :
    ∃ r y, Turn (data p).length z n r y ∧ At p O y k U ∧
      budget (data p).length O+r=budget (data p).length U+z.pose.lag := by
  let u := (2*n+1)*2^j
  have m : O+(z.pose.time+u)=U := by rw [←Nat.add_assoc,f.date];exact e
  have g := face_at (p:=p) m a
  let y := face p O (z.pose.time+u) k
  have l : z.pose.lag≤lag (index p y k) := by
    rw [f.delay]
    have i := (panel p).decreasing h
    simp only [lag,index,ForwardDuet.distance]
    omega
  refine ⟨_,y,⟨u,f.pulse n,rfl,rfl,?_⟩,g,?_⟩
  · have x : z.pose.scene=view (film p O (index p z j).time)
        z.pose.lag (rail (-2) z.pose.lag) := by
      rw [f.scene,film,index];dsimp only;rw [f.date]
    rw [x,ForwardLocal.follows_ray f.aligned]
    exact ForwardLocal.located g.aligned l
  rw [←Nat.add_assoc,ForwardLocal.total,f.date,←e,ForwardDuet.times]
  unfold u
  omega

end Rule30.ForwardEdge
