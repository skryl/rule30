import Rule30.CouplerLeadChoices

/-! A diagnostic edit one visit before a scheduled low
suppresses both that low and its three-tick report. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}
variable {m : Nat}

theorem arrive (h : Ready x a) (e : FirstLow x a (k+2)) :
    let y := run x (11*(k+1))
    Ready y a ∧ Warning y a ∧ Socket y a ∧ result y a=true :=
  ⟨before h (fun j g => e.2 j (by omega)),(warning h e.2).mp e.1,
    (lateVote h e.2).mp e.1⟩

theorem clearUntil (h : Ready x a) (c : ¬Low x a 0) (d : ¬Low x a 1)
    (s : i+14≤a) (l : (2-a+i)%13=1) (r : ↑t<2*(a-i)+29) : ¬pulse x i t := by
  by_cases v : ∃k,Low x a k
  · obtain ⟨j,p⟩ := firstLow v
    have n : j≠0 := fun q => c (q ▸ p.1)
    have y : j≠1 := fun q => d (q ▸ p.1)
    obtain ⟨u,g,f,_⟩ := timed h s l p
    exact f.2 _ (by omega)
  exact absent l (fun j _ => quiet h (fun o z => v ⟨o,z⟩) j (by omega))

theorem removed (h : Ready x a) (e : FirstLow x a (k+2)) (v : admissible m=true)
    (s : i+14≤a) (l : (2-a+i)%13=1) (r : ↑t<2*(a-i)+29) :
    ¬pulse (edit (run x (11*(k+1))) a m) i t := by
  obtain ⟨g,y,_⟩ := arrive h e
  obtain ⟨b,c,d⟩ := cancel g y v
  exact clearUntil b c d s l r

theorem launched (h : Ready x a) (w : Warning x a) (s : i+14≤a) (l : (2-a+i)%13=1) :
    ∃u : Nat,↑u=2*(a-i)+18 ∧ First x i u ∧ live (run x u) i := by
  obtain ⟨d,g⟩ := (interpret h.1.1).mp w
  have e : FirstLow x a 1 := by
    refine ⟨d.driven.mpr g,?_⟩
    intro j r
    rw [show j=0 by omega]
    simp [Low,run,d.high]
  obtain ⟨u,p,f⟩ := timed h s l e
  exact ⟨u,by omega,f⟩

end Rule30.Coupler.Wicket.Lead
