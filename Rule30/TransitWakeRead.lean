import Rule30.TransitWakeEdit

/-!
A fixed pair of stationary cells can be used as an external reader
of the growing register. A window from t through 2t at the original
edge suffices for every tap that has crossed it by t. No detector
is installed or cell changed in the ordinary evolution. The reader
uses a buffer whose length grows with the observation.
-/
namespace Rule30.Transit.Wake
open Carrier (ray)
open Center (Edge)
open Arithmetic (Tape Agree)

abbrev Trace := Nat → Bool × Bool

def window (x : Row) (b : Int) (t : Nat) : Trace :=
  fun k => (run x (t+k) b,run x (t+k) (b+1))

def pull (w : Trace) : Trace :=
  fun k => (localRule (w (k+1)).1 (w k).1 (w k).2,(w k).1)

def inspect (w : Trace) : Nat → Bool
  | 0 => (w 0).1
  | n+1 => inspect (pull w) n

def readings (w : Trace) (b : Int) (t : Nat) (j : Nat → Int) : Tape :=
  fun i => inspect w (b+t-j i).toNat

variable {x y : Row} {a b j : Int} {p i m t : Nat}

theorem pull.window (x : Row) (b : Int) (t : Nat) :
    pull (Wake.window x b t)=Wake.window x (b-1) t := by
  funext k
  simp [pull,Wake.window,← Nat.add_assoc,run,step,localRule,Bool.xor_assoc]

theorem inspect.spec (x : Row) (b : Int) (t d : Nat) :
    inspect (window x b t) d=run x t (b-d) := by
  induction d generalizing b with
  | zero => simp [window,inspect]
  | succ d ih =>
    rw [inspect,pull.window,ih,show b-1-↑d=b-↑(d+1:Nat) by omega]

theorem inspect.finite {w v : Trace} {d : Nat} (h : ∀ k, k≤d → w k=v k) :
    inspect w d=inspect v d := by
  induction d generalizing w v with
  | zero => rw [inspect,inspect,h 0 (Nat.le_refl _)]
  | succ d ih =>
    rw [inspect,inspect]
    apply ih
    intro k u
    rw [pull,pull,h k (by omega),h (k+1) (by omega)]

theorem inspect.ray (x : Row) (crossed : j≤b+t) :
    inspect (window x b t) (b+t-j).toNat=ray x t j := by
  rw [inspect.spec,Carrier.ray,show b-↑(b+t-j).toNat=j-↑t by omega]

/-- A trace buffer whose values after tick 2t are arbitrary. -/
theorem reader (e : Edge x a) (w : Trace) (data : ∀ k, k≤t → w k=window x a t k)
    (hi : tap x a m≤a+t) : Agree (m+1) (readings w a t (tap x a)) (raw x a t) := by
  intro i l
  have mono (u : Nat) (lo : i≤u) : tap x a i≤tap x a u := by
    induction lo with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (Int.le_of_lt (tap.next e _))
  have low := tap.low e i
  rw [readings,inspect.finite (v:=window x a t) (fun k lt => data k (by omega))]
  exact inspect.ray _ (Int.le_trans (mono m (by omega)) hi)

/-- The isolated edit is detectable in every sufficiently late
observation window, independently of any intervening cells. -/
theorem Rail.detect (h : Rail x p j) (crossed : j≤b+t) :
    ∃ k, k≤(b+t-j).toNat ∧ window (edit x j) b t k≠window x b t k := by
  apply Classical.byContradiction
  intro never
  have eq : ∀ k, k≤(b+t-j).toNat → window (edit x j) b t k=window x b t k :=
    fun k l => Classical.byContradiction fun ne => never ⟨k,l,ne⟩
  have z := inspect.finite eq
  rw [inspect.ray _ crossed,inspect.ray _ crossed,h.edited] at z
  simp at z

end Rule30.Transit.Wake
