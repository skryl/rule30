import Rule30.DoubleRelayBobbinTrackBinaryCost
import Rule30.DoubleRelayBobbinTrackDelay

/-! Lower bounds on actual ordinary tag execution for every live
prefix of a two-counter computation. A zero exit costs two controller
passes. Every other instruction costs three extra passes per address
bit after the level grows. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Binary
open Weave.Counter (Program duration Fits encode controller level)
open Weave.Counter.Small (symbols)
set_option Elab.async false
variable {Q : Type} {n : Nat}

def Live (p : Program Q) (s : Two.Config Q) (j : Nat) :=
  ∀i<j,¬Two.stopped p (iterateSource (Two.step p) s i)

def sweeps (p : Program Q) (s : Two.Config Q) (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => duration p s k+sweeps p (Two.step p s) (k+1) j

theorem lower (p : Program Q) (s : Two.Config Q) (k j : Nat) :
    2*j≤sweeps p s k j := by
  induction j generalizing s k with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have f : 2≤duration p s k := by rw [duration];split <;> omega
    rw [Nat.mul_succ,Nat.add_comm,sweeps]
    exact Nat.add_le_add f (ih _ _)

private theorem compose {X : Type} (f : X → X) (x : X) (k l : Nat) :
    iterateSource f x (k+l)=iterateSource f (iterateSource f x k) l := by
  induction k generalizing x with
  | zero => simp [iterateSource]
  | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem reach (p : Program Q) (s : Two.Config Q) (k j : Nat) (e : Fits s k)
    (h : Live p s j) :
    iterateSource (step (controller p)) (encode s k) (sweeps p s k j)=
      encode (iterateSource (Two.step p) s j) (k+j) := by
  induction j generalizing s k with
  | zero => rfl
  | succ j ih =>
    have g : ¬Two.stopped p s := h 0 (Nat.succ_pos _)
    have u : Live p (Two.step p s) j := fun i l => h (i+1) (Nat.succ_lt_succ l)
    rw [sweeps,compose,(Weave.Counter.instruction p s k e g).2,
      ih _ _ (Weave.Counter.nextFits p s k e) u,iterateSource,Nat.succ_add,Nat.add_succ]

theorem live_word (p : Program Q) (s : Two.Config Q) (j : Nat) (h : Live p s j) :
    iterateSource (step (Weave.Counter.Small.machine p)) (Weave.Counter.Small.input s)
      (sweeps p s (level s) j)≠[] := by
  intro b
  have e := Weave.Counter.Small.simulate p s (sweeps p s (level s) j)
  rw [b,List.map_nil,Weave.Counter.compact,reach _ _ _ _ (Weave.Counter.fits_compact _) h] at e
  exact Weave.Counter.present _ _ e.symm

theorem initial_kind (p : Program Q) (s : Two.Config Q) (j : Nat) (h : Live p s j)
    (g : 0<sweeps p s (level s) j) :
    kind (Weave.Counter.Small.machine p) (Weave.Counter.Small.input s)=.localStep := by
  have pj : 0<j := by cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ g)
    | succ j => exact Nat.succ_pos _
  have a : ¬Two.stopped p s := h 0 pj
  rw [Weave.Counter.Small.shape,Weave.Counter.Small.start,Weave.Counter.compact,
    encode,Weave.Counter.pack,Weave.Index.kind_array _ _ _ (Weave.Counter.positive _)]
  change (if Weave.Counter.stopping p s.pc then Kind.halt else .localStep)=_
  rw [if_neg (fun b => a ((Weave.Counter.halting p s).mp b))]

def amplification (p : Program (Fin n)) :=
  (symbols n).capacity (Weave.Counter.Small.machine p)

def volume (p : Program (Fin n)) (s : Two.Config (Fin n)) (j : Nat) :=
  8*((Weave.Counter.width (level s)+1)*amplification p^j*(payload p).length)

theorem peak_exact (p : Program (Fin n)) (s : Two.Config (Fin n)) (j : Nat)
    (h : Live p s j) :
    Peak (CTS.initial (source p) (input p s)) (volume p s (sweeps p s (level s) j)) := by
  have a := (symbols n).amplified (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.nonempty p) (Weave.Counter.Small.correct p s).1
    _ (live_word p s j h) (initial_kind p s j h)
  have e : (Weave.Counter.Small.input s).length=Weave.Counter.width (level s) := by
    rw [Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,Weave.Counter.length]
  rw [e] at a
  rw [volume,payload,Alphabet.program_length]
  exact a

theorem peak (p : Program (Fin n)) (s : Two.Config (Fin n)) (j : Nat) (h : Live p s j) :
    Peak (CTS.initial (source p) (input p s)) (volume p s (2*j)) := by
  apply (peak_exact p s j h).lower
  have g : 0<amplification p := (symbols n).capacity_pos _
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g (lower _ _ _ _))))

theorem delay (p : Program (Fin n)) (s : Two.Config (Fin n)) (j : Nat) (h : Live p s j)
    {t : Nat} (d : CTS.halted (iterateSource CTS.next (CTS.initial (source p) (input p s)) t)) :
    volume p s (2*j)≤t := (peak p s j h).time d

end Rule30.DoubleRelay.Bobbin.Track.Binary
