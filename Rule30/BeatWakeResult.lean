import Rule30.BeatWakePath
import Rule30.CouplerBeatGap

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! Classification for every initially clocked western half-row
with any eventually periodic eastern exterior. -/

theorem only (h : Ready x a) (c : East x) : Sleep x a ↔ x=clock a 0 :=
  reduction gap h c

theorem alarm (h : Ready x a) (c : East x) :
    (∃s,Pair x (a-1) s) ↔ x≠clock a 0 := by
  constructor
  · rintro ⟨s,g⟩ e
    exact (only h c).mpr e s g
  intro f
  exact Classical.byContradiction (fun v => f ((only h c).mp (fun t g=>v ⟨t,g⟩)))

theorem triggers (h : Ready x a) (c : East x) :
    (∃k,Low x a k) ↔ x≠clock a 0 := by
  rw [←alarm h c]
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨j,_,e⟩ := earlier l
    exact ⟨_,(timed h e).1⟩
  rintro ⟨s,v⟩
  obtain ⟨j,g,_⟩ := source h v
  exact ⟨_,g.1⟩

end Rule30.Coupler.Beat.Wake
