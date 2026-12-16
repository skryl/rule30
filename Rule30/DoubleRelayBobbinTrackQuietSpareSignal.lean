import Rule30.DoubleRelayBobbinTrackQuietSparePlay

/-! A first time for the site-73 alert and its actual downstream
effect after any admissible edit sequence. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

theorem signal (m n : Nat) (b u w : Bool) (z : Row) (ps : Edits) (l : ps.length≤m+1) :
    let y := play m n ps 0 (device m n b u true w z)
    let t := Welcome.arrival (duration m) n
    let f := fun s => y s 73
    ((tally b u ps).1=(tally b u ps).2 →
      Welcome.five f (t+43) ∧ (∀s<t+43,¬Welcome.five f s) ∧
      Tow.Chime.trip (fun s => y s 0) (t+73+215)) ∧
    ((tally b u ps).1≠(tally b u ps).2 → ∀s,f s=Welcome.field s 73) := by
  obtain ⟨r,c,e,g⟩ := (Live.start m n b u w z).reflect ps (by omega)
  have hcol : (fun s => play m n ps 0 (device m n b u true w z) s 73)=Welcome.line r := by
    funext s
    simpa [hear] using congrFun c s
  simp only [Nat.mul_zero,Nat.sub_zero] at g
  dsimp only
  rw [hcol]
  constructor
  · intro a
    have h := e.2.1 (beq_iff_eq.mpr a)
    refine ⟨h.first.1,h.first.2,?_⟩
    have d : 2*m≤Welcome.arrival (duration m) n := by unfold Welcome.arrival duration;omega
    unfold Tow.Chime.trip
    dsimp only
    rw [g _ (by omega),g _ (by omega),g _ (by omega)]
    exact h.accept.signal.1
  intro a
  intro s
  exact (congrFun hcol s).trans (e.2.2 (by simp [a]) s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
