import Rule30.TrackFrontPath

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {q a b i : Int} {t : Nat}

theorem unique (h : Spot x q a) (g : Spot x q b) : a=b := by
  rcases Int.lt_trichotomy a b with u|u|u
  · exact False.elim (h.2 (QueueVeto.FuseTrack.History.field g.1 a u))
  · exact u
  exact False.elim (g.2 (QueueVeto.FuseTrack.History.field h.1 b u))

theorem across (h : Spot x q a) (l : i≤a) (g : Spot (run x t) (q+39*↑t) b) (r : b≤i) :
    ∃s,s≤t ∧ Spot (run x s) (q+39*↑s) i := by
  induction t generalizing b with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero] at g
    have := unique h g
    exact ⟨0,by omega,by simpa [run,show i=a by omega] using h⟩
  | succ t ih =>
    obtain ⟨c,k,_⟩ := walk h t
    by_cases d : c≤i
    · obtain ⟨s,v,w⟩ := ih k d
      exact ⟨s,by omega,w⟩
    have e := g
    unfold Spot at e
    rw [run,show q+39*↑(t+1:Nat)+b=q+39*↑t+c+39+(b-c) by omega] at e
    have := Edge.lower k e
    exact ⟨t+1,by omega,by rwa [show i=b by omega]⟩

theorem crossing (h : Spot x q a) (l : 16≤mark x q a) (s : i≤a) :
    ∃t : Nat,2*(a-i)≤↑t+6 ∧ ↑t≤2*(a-i)+15 ∧ Spot (run x t) (q+39*↑t) i := by
  obtain ⟨b,g,_,k⟩ := irrevocable h l (2*(a-i)+15).toNat
  obtain ⟨t,v,w⟩ := across h s g (by omega)
  obtain ⟨c,p,f,r⟩ := QueueVeto.FuseTrack.Boundary.speed h.1 t
  have m : c≤i := by
    apply Int.le_of_not_gt
    intro u
    apply w.2
    rw [f _ u]
    have l := QueueVeto.FuseTrack.Phase.agree w.1 f
    apply same
    omega
  exact ⟨t,by omega,by omega,w⟩

end Rule30.TrackFront
