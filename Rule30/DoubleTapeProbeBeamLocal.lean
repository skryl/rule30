import Rule30.DoubleTapeProbeBeamFind

/-! Causality of the two reading phases. The stop decision is
already final at the end of the first successful trial. All
other information is obtained in the following two periods.
Changing any later samples leaves both outputs fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

variable {f g : Nat → Bool} {r k d h t i : Nat}

def contact (k h : Nat) := ticks k*(h+1)+2*ticks k

theorem trial.time (p : i≤h) :
    ticks k*i<ticks k*(h+1) ∧ ticks k*i+ticksHalf k<ticks k*(h+1) := by
  have a := Nat.mul_le_mul_left (ticks k) p
  have b := ticks.ok k
  rw [Nat.mul_succ]
  omega

theorem trial.clean (p : i≤h) (e : ∀ u<ticks k*(h+1), f u=g u) :
    trial f k i=trial g k i := by
  have a := trial.time (k:=k) p
  rw [trial,trial,e _ a.1,e _ a.2]

theorem seek.local (l : d+h=address k)
    (e : ∀ u<ticks k*(h+1), f u=bitAt t k d h u) : seek k f=h := by
  have a : address k<ticks k := address.less _
  refine seek.first (by omega) (fun i p => ?_) ?_
  · rw [trial.clean (by omega) e,trial.result (by omega) (by omega),
      decide_eq_false (by omega)]
  rw [trial.clean (by omega) e,trial.result (by omega) (by omega),decide_eq_true l]

theorem seek.future (l : d+h=address k) (p : h≤i) : seek k (bitAt t k d i)=h := by
  apply seek.local (t:=t) l
  intro u v
  have b := ticks.ok k
  have m : u/ticks k<h+1 :=
    (Nat.div_lt_iff_lt_mul (Nat.lt_trans b.1 b.2)).mpr (by rw [Nat.mul_comm];exact v)
  rw [bitAt,bitAt,rayAt,rayAt,show min (u/ticks k) i=min (u/ticks k) h by omega]

theorem recent.prefix (e : ∀ u<i, f u=g u) : recent f i=recent g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recent,recent,e _ (by omega),ih (fun u l => e u (by omega))]

theorem record.prefix (r : Nat) (e : ∀ u<2*ticks k, f u=g u)
    (a : d<ticks k) (b : i≤radix (k+1)) :
    record r d f i=record r d g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have l : 256*i+d/2+1≤2*ticks k := by unfold ticks at a ⊢;omega
    have q : candidate r d f i=candidate r d g i := by
      rw [candidate,candidate,recent.prefix (i:=256*i+d/2+1) (f:=f) (g:=g)
        (fun u v => e _ (by omega))]
    rw [record,record,ih (by omega),q]

theorem scan.local (a : r%16=t%16) (l : d+h=address k)
    (e : ∀ u<contact k h, f u=bitAt t k d h u) :
    scan k r d f=(h,wait (start t) (k+1)) := by
  have b := seek.local l (t:=t) (f:=f) (fun u v => e u (by unfold contact;omega))
  rw [←scan.correct a l,scan,scan,b,seek.correct t l]
  have m : address k<ticks k := address.less _
  simp only [listen]
  rw [record.prefix r (k:=k)
    (g:=fun i => bitAt t k d h (ticks k*(h+1)+i))
    (fun i q => e _ (by unfold contact;omega)) (by omega) (Nat.le_refl _)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
