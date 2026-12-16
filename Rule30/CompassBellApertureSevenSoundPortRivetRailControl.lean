import Rule30.CompassBellApertureSevenSoundPortRivetRailEdit

/-! An instruction change affects the running value exactly
according to the replacement operation. Editing the running value
itself tests the whole remaining suffix, even when no edit of the
original input could ever produce that value. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

theorem operand (n : Nat) (ps qs : Program) (p : Op) (x : Row) (j : Bool) :
    let m:=location (ps++p::qs).length n ps.length
    Pin.Verdict (Pin.change (install n (ps++p::qs) x) (control m j) (ticks ps))
      (ticks (ps++p::qs)) n (answer n (ps++change p j::qs) x) := by
  have h := (loaded n (ps++p::qs) x).1
  obtain ⟨g,v⟩ := loaded n (ps++change p j::qs) x
  have a : ticks (ps++change p j::qs)=ticks (ps++p::qs) := by
    simp only [ticks,List.length_append,List.length_cons]
  rw [a] at g v
  have r := (Pin.splice h g (by rw [duration];omega) (reuse ps qs p n x j).symm).result
  rwa [v] at r

theorem endpointAfter (ps qs : Program) (n : Nat) :
    station (location (ps++qs).length n ps.length) qs=Pin.site (ticks ps+ticks qs) n := by
  rw [←duration,←endpoint,station,station,location,List.length_append];omega

theorem register (n : Nat) (ps qs : Program) (x : Row) :
    let m:=location (ps++qs).length n ps.length
    let r:=evaluate ps (x (origin (ps++qs).length n))
    Pin.Verdict (Pin.change (install n (ps++qs) x) m (ticks ps))
      (ticks (ps++qs)) n (evaluate qs (!r)) := by
  let m:=location (ps++qs).length n ps.length
  let z:=upper ps (origin (ps++qs).length n) x
  have b : Sentry.flip (run (install n (ps++qs) x) (ticks ps)) m=
      board qs m (finish (ps++qs).length n) (Sentry.flip z m) := by
    rw [install,advance];exact flipRegister qs m _ _
  obtain ⟨a,c⟩ := arrive qs m (finish (ps++qs).length n) (Sentry.flip z m)
  have e : station m qs=Pin.site (ticks ps+ticks qs) n := endpointAfter ps qs n
  have f : finish (ps++qs).length n=Pin.panel (Pin.base (ticks ps+ticks qs) n) := by
    rw [←duration];rfl
  have v : Sentry.flip z m m=(!evaluate ps (x (origin (ps++qs).length n))) := by
    rw [Sentry.flip,Tower.trial,if_pos rfl]
    exact congrArg Bool.not (storage ps (origin (ps++qs).length n) x)
  rw [←b,e,f] at a
  rw [←b,e,v] at c
  have h := (loaded n (ps++qs) x).1
  rw [duration] at h
  have u := edited (m:=m) h a
  rw [c] at u
  rw [duration]
  exact u

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
