import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkWatch
import Rule30.LampStopBorrowToggleContactForkRay

/-!
Diagnostic one-cell edits, separate from the autonomous runs.
At any age from the write to contact, the same single intervention
reverses the stationary detector with no change at all to the
moving controller. This exhibits both the live western signal
and the causal independence of the later eastern computation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Rule30.LampStop.Borrow.Toggle
open Rule30.LampStop.Borrow.Toggle.Contact.Fork (rim)
set_option maxRecDepth 7000
set_option maxHeartbeats 3800000

/-- Absolute rows of the separate experiment. -/
def trial (x : Row) (k t n : Nat) :=
  if n<t then Rule30.run x n else Rule30.run (Contact.Fork.altered x (date k) t) (n-t)

theorem support (x : Row) (k t : Nat) :
    let i := Contact.Fork.site (date k) t
    trial x k t t i=(!Rule30.run x t i) ∧
      ∀j,j≠i → trial x k t t j=Rule30.run x t j := by
  simp only [trial,if_neg (Nat.lt_irrefl t),if_false,Nat.sub_self,Rule30.run]
  exact Contact.Fork.one _ _ _

variable {t k : Nat}

theorem preserved (x : Row) (a : 8≤t) (n : Nat) (i : Int) (l : rim k+↑n≤i) :
    trial x k t n i=Rule30.run x n i := by
  rw [trial]
  split
  · rfl
  rename_i h
  have q : ∀j,rim k+↑t≤j → Contact.Fork.altered x (date k) t j=Rule30.run x t j :=
    fun j u=>(Contact.Fork.one _ _ _).2 j (by unfold Contact.Fork.site rim at *;omega)
  have z := Ruler.same q (n-t) (i-↑(n-t:Nat)) (by omega)
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel,←run_add,Nat.add_sub_of_le (by omega)] at z

theorem unchanged (x : Row) (a : 8≤t) (j : Nat) :
    read (center (trial x k t (duration j)) (rim k+↑(duration j)))=observed x (rim k) j := by
  have e (i : Int) (u : 2≤i) :
      center (trial x k t (duration j)) (rim k+↑(duration j)) i=sample x (rim k) j i := by
    rw [sample,center,center,Ruler.frame,preserved _ a _ _ (by omega)]
    congr 1;omega
  unfold observed read acc
  simp only [e 6 (by decide),e 7 (by decide),e 8 (by decide),e 5 (by decide),
      e 4 (by decide),e 3 (by decide),e 2 (by decide)]

theorem redirected (y : Row) (B G H D L : Bool) (a : 8≤t) (l : t≤date k) :
    Contact.Landed (Contact.Fork.altered (link y k B G H D L) (date k) t) y
      (!(rotate (gate B G H D L) k)) (date k-t) :=
  Contact.Fork.flipped (k:=k) (seed _ _ _ _ _ _) (load _ _ _ _ _ _) _ a l

theorem rerouted (B G H : Bool) (a : 8≤t) (l : t≤date 42) (n : Nat) :
    Probe.detector.fires (trial (watch B G H) 42 t n) ↔
      gate B G H true true=false ∧ ∃j,n=report j := by
  rw [trial]
  split
  · rename_i e
    rw [watch,iff_false_left ((landed _ _ _ _ _ _ _).silent n (by omega))]
    rintro ⟨_,j,f⟩
    unfold date at l
    unfold report duration check at f
    omega
  rename_i e
  rw [watch,(redirected _ _ _ _ _ _ a l).infinite]
  constructor
  · rintro ⟨m,d,h,u⟩
    rw [held,even,Bool.not_eq_true'] at u
    have r : m%4096=1023 := by
      rw [listen] at h
      split at h
      · assumption
      contradiction
    refine ⟨u,m/4096,?_⟩
    unfold date at d l
    unfold report duration check
    omega
  rintro ⟨d,j,f⟩
  refine ⟨1023+4096*j,?_,?_,?_⟩
  · unfold report duration check at f
    unfold date at l ⊢
    omega
  · rw [listen,if_pos (by omega)]
  rw [held,even,d];rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
