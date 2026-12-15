import Rule30.DoubleRouteAlarmCore

/-!
Before the first report the spatial detector remains silent. Only the
written prefix and the first slot can extend far enough to reach it.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Rotor.Front.Pair.Compass.Switch (Strip)
open Guard

private def before (w d : Bool) (t : Fin 4) (k : Nat) :=
  if k<80 then Pulse.path (Pulse.prefix (mask w d) 136170513) 80
    (Pulse.sample 0 (fun _ => t)) k
  else Pulse.path 136170513 128 (Pulse.bits (mask w d)) (k-80)

private theorem span (w d : Bool) (t : Fin 4) {k : Nat} (l : k<208) :
    Span (before w d t k) (packet w d t) k := by
  rw [before]
  split
  · exact Pulse.path_span _ _ _ (by omega)
  have p := (Pulse.path_span 136170513 128 (Pulse.bits (mask w d))
    (d:=k-80) (by omega)).add (Pulse.write_span _ 0 80 (Pulse.sample 0 (fun _ => t)))
  rw [show k-80+80=k by omega] at p
  exact p

/-- Sweep the chronology once, checking each new word. -/
private def quiet (f : Nat → Bool) (x : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let y := 2*H x+(f n).toNat
    decide (y%2^65≠target) && quiet f y n

private theorem append (f : Nat → Bool) (x k n : Nat) :
    Pulse.write x f k (n+1)=Pulse.write (2*H x+(f (k+n)).toNat) f k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Pulse.write,ih,show k+1+n=k+(n+1) by omega]
    rfl

private theorem quiet_path (f : Nat → Bool) (x n k : Nat) (l : k<n)
    (h : quiet f x n=true) : Pulse.path x n f k%2^65≠target := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [quiet,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : k=n
    · subst k
      rw [Pulse.path,show n+1-n=1 by omega,Pulse.write,Pulse.write]
      exact h.1
    rw [Pulse.path,show n+1-k=n-k+1 by omega,append,show k+(n-k)=n by omega]
    exact ih _ (by omega) h.2

set_option maxRecDepth 5000 in
private theorem check_slot : ∀ (w d : Bool) (t : Fin 4), t≠0 →
    quiet (Pulse.sample 0 (fun _ => t)) (Pulse.prefix (mask w d) 136170513) 80=true :=
  by decide +kernel

set_option maxRecDepth 5000 in
private theorem check_header : ∀ (w d : Bool),
    quiet (Pulse.bits (mask w d)) 136170513 128=true := by decide +kernel

private theorem small (w d : Bool) (t : Fin 4) : packet w d t<2^236 := by
  revert w d t
  decide +kernel

/-- No previous tick can match the detector, including on an
arbitrarily long approach to the first report. -/
theorem early {x : Row} {w d : Bool} {t : Fin 4} {v k : Nat} (nz : t≠0)
    (a : Strip x 0 v) (b : Strip (run x k) 0 (packet w d t)) :
    ¬detector.fires x := by
  have e : Strip (run x k) (0+k) (packet w d t >>> k) := by
    intro j
    rw [Nat.testBit_shiftRight,← b,Int.natCast_add,Int.add_assoc]
  have f := strip_unique (strip_after a k) e
  by_cases l : k<208
  · have eq : v=before w d t k := power_inj (f.trans (Eq.symm (span w d t l)))
    rw [matches_word a,eq]
    by_cases g : k<80
    · rw [before,if_pos g]
      exact quiet_path _ _ _ _ g (check_slot w d t nz)
    rw [before,if_neg g]
    exact quiet_path _ _ _ _ (by omega) (check_header w d)
  have z (n : Nat) : power n 0=0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  have q : v >>> 63=0 := by
    apply power_inj (n:=k)
    rw [← power_shift,f,z,← Nat.shiftRight_add,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (small w d t)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro h
  have u := (fires x).mp h 63 (by decide)
  have g : x 63=false :=
    (a 63).trans (by rw [show 63=63+0 by rfl,← Nat.testBit_shiftRight,q];rfl)
  change x 63=true at u
  rw [g] at u
  exact Bool.noConfusion u

end Rule30.Double.Route.Toffoli.Alarm
