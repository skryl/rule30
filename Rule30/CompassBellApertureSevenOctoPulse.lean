import Rule30.CompassBellApertureSevenOctoLaunch

/-!
Specialize the prefix checker to one word at a time. A one on the
right edge masks the unknown neighbor, retaining the entire width.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo

def retain (w y : Nat) := if y.testBit (w-1) then w else w-1

theorem stableTick {x y w : Nat} (m : Match x y w) (c : Bool) :
    Match (Watched.tick c x) (Watched.tick c y) (retain w y) := by
  intro i l
  by_cases u : i+1<w
  · cases i with
    | zero => rw [tick_zero,tick_zero,m _ (by omega),m _ (by omega)]
    | succ i => rw [tick_next,tick_next,m _ (by omega),m _ (by omega),m _ (by omega)]
  unfold retain at l
  split at l
  · rename_i v
    rw [show w-1=i by omega] at v
    cases i with
    | zero => rw [tick_zero,tick_zero,m _ (by omega),v];simp [localRule]
    | succ i => rw [tick_next,tick_next,m _ (by omega),m _ (by omega),v];simp [localRule]
  omega

def trace (b : Bool) : List Bool → Nat → Nat → Bool
  | [],w,y => decide (0<w) && y.testBit 0 == b
  | c::cs,w,y => decide (0<w) && (c || !y.testBit 0) &&
      trace b cs (retain w y) (Watched.tick c y)

theorem traceSound {x y w : Nat} {cs : List Bool} {b : Bool} (m : Match x y w)
    (h : trace b cs w y=true) :
    let p := cs.map Motion.Op.pulse
    Motion.legal p x=true ∧ (Motion.result p x).testBit 0=b := by
  induction cs generalizing w x y with
  | nil =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨rfl,(m 0 h.1).trans h.2⟩
  | cons c cs ih =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,v⟩ := ih (stableTick m c) h.2
    refine ⟨?_,v⟩
    rw [List.map_cons,Motion.legal,Motion.Op.ok,m _ h.1.1,h.1.2,Bool.true_and]
    exact a

end Rule30.Watched.Control.Seven.Edge.Octo
