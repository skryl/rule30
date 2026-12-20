import Rule30.LampStopBorrowToggleContactStridePort

/-! The same physical cell is copied to every successive launch
in the moving frame until it encounters a genuine terminal pulse.
At every launch the prescribed western prefix returns unchanged. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

variable {x z : Row} {n k N t : Nat} {j : Int} {v b : Bool}

private theorem commonWest {u : Nat → Nat} (a : Window x z j N)
    (h : ∀r,r<t → Has (frame x r) j 2 (u r))
    (g : ∀r,r<t → Has (frame z r) j 2 (u r)) :
    Window (frame x t) (frame z t) j N := by
  induction t with
  | zero => rwa [Ruler.origin,Ruler.origin]
  | succ t ih =>
    have q := ih (fun r l => h r (by omega)) (fun r l => g r (by omega))
    have d : ∀i,j-↑N≤i → i<j+2 → frame x t i=frame z t i := by
      intro i l r
      by_cases e : i<j
      · exact q i l e
      have f := (h t (by omega) (i-j).toNat (by omega)).symm.trans (g t (by omega) _ (by omega))
      rwa [show j+↑(i-j).toNat=i by omega] at f
    intro i l r
    rw [HiddenTile.advance,HiddenTile.advance,d _ l (by omega),d _ (by omega) (by omega),
      d _ (by omega) (by omega)]

theorem Ready.visit (h : Ready z j (stride N*n) v b) (e : k≤n) :
    let y := frame (frame z 42) (stepTime N k)
    y (j-193)=output b (decide (k=n)) v ∧ Window y (frame z 42) (j-193) N := by
  have p := sample (h.stock e)
  have q := sample (h.stock (Nat.zero_le n))
  rw [stepTime,Nat.mul_zero,Ruler.origin] at q
  dsimp only
  rw [←Ruler.add,Nat.add_comm 42,Ruler.add]
  exact ⟨p.2,commonWest (fun i l u => h.rewind e i (by omega) (by omega)) p.1 q.1⟩

theorem Ready.later (h : Ready z j (stride N*n) v b) (e : k≤n) :
    Ready (frame z (stepTime N k)) j (stride N*(n-k)) v b := by
  have a : stride N*(n-k)+stride N*k=stride N*n := by
    rw [←Nat.mul_add,Nat.sub_add_cancel e]
  constructor
  · intro i r w t l
    rw [←Ruler.add,←Ruler.add,←Nat.add_assoc]
    apply h.active i r w
    unfold stepTime
    rw [Nat.mul_assoc]
    omega
  · intro m r
    rw [←Ruler.add,stepTime,Nat.mul_assoc,←Nat.mul_add]
    have q := h.phase (stride N*k+m) (by omega)
    rw [show decide (stride N*k+m=stride N*n)=decide (m=stride N*(n-k)) by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega] at q
    exact q
  intro i u
  rw [h.rewind e _ (by omega) (by omega)]
  exact h.plate i u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
