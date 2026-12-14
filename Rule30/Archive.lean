import Rule30.Fanout
import Rule30.Ruler

/-!
An unbounded number of simultaneous, disjoint literal copies of an
arbitrary finite binary message on a single Rule 30 row with blank
tails. Earlier windows return as a new one is created farther left.
The schedule is independent of every data bit.
-/
namespace Rule30.Archive
open Fanout (seed width)
open Ruler (frame same origin add)

def span (n t : Nat) := width n + 3*t
def wait (n t : Nat) := 2^(span n t)

def epoch (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => epoch n k + wait n (epoch n k)

/-- Position relative to a coordinate moving one site right per tick. -/
def slot (n i : Nat) : Int := -2*↑(epoch n i)

def guarded (n i : Nat) (a : Int) := -(epoch n i:Int) ≤ a ∧ a < width n
def lower (n i : Nat) : Int := -3*↑(epoch n i)
def upper (n i : Nat) : Int := slot n i + ↑(width n)
def site (n i k : Nat) : Int := ↑(epoch n k)+slot n i

theorem room (n t : Nat) : width n+3*t < wait n t := Nat.lt_two_pow_self

theorem increases (n k : Nat) : epoch n k < epoch n (k+1) := by
  have := room n (epoch n k)
  rw [epoch]
  omega

theorem monotone (n : Nat) {i k : Nat} (h : i ≤ k) : epoch n i ≤ epoch n k := by
  induction k with
  | zero => simp [show i=0 by omega]
  | succ k ih =>
    by_cases eq : i=k+1
    · simp [eq]
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (increases _ _))

theorem large (n k : Nat) : k ≤ epoch n k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := increases n k; omega

theorem ordered (n : Nat) {i j : Nat} (h : i < j) : upper n j < lower n i := by
  have a := monotone n (show i+1 ≤ j by omega)
  rw [epoch] at a
  have := room n (epoch n i)
  unfold upper lower slot
  omega

theorem disjoint (n k : Nat) {i j : Nat} (h : i < j) {a b : Int}
    (lo : guarded n i a) (hi : guarded n j b) :
    site n j k+b < site n i k+a := by
  have := ordered n h
  unfold guarded at lo hi
  unfold upper lower slot at this
  unfold site slot
  omega

theorem duration (n k : Nat) : 2^n ∣ epoch n k := by
  induction k with
  | zero => rw [epoch]; exact Nat.dvd_zero _
  | succ k ih =>
    rw [epoch]
    apply Nat.dvd_add ih
    have := Fanout.room n
    exact Nat.pow_dvd_pow 2 (by unfold span;omega)

def Finite (x : Row) (n : Nat) := ∀ j ≥ (width n:Int), x j = false

variable {n i k : Nat} {x : Row}

theorem Finite.future (h : Finite x n) (t : Nat) : Finite (frame x t) n := by
  let s := (width n:Int)-1
  intro j hj
  have eq := Cascade.ahead x s (fun i hi => h i (by unfold s at hi;omega))
    t (s-j) (by unfold s;omega)
  unfold Cascade.frame at eq
  rwa [show s+↑t-(s-j)=j+↑t by omega] at eq

/-- A wait preserves every site from the current guard to positive
infinity. The rightmost blank tail is the only hypothesis. -/
theorem Finite.refresh (h : Finite x n) (i t : Nat) (j : Int) (hj : lower n i ≤ j) :
    frame x (t+wait n (epoch n i)) j = frame x t j := by
  let s := (width n:Int)-1
  have u := Cascade.prefix_period x s (fun i hi => h i (by unfold s at hi;omega))
    (span n (epoch n i)) t (s-j) (by unfold s span; unfold lower at hj;omega)
  unfold Cascade.frame at u
  rw [show s+↑(t+2^(span n (epoch n i)))-(s-j)=j+↑(t+wait n (epoch n i)) by
    unfold wait;omega, show s+↑t-(s-j)=j+↑t by omega] at u
  exact u

theorem Finite.retains (h : Finite x n) (a : i ≤ k) (t : Nat)
    (j : Int) (hj : lower n i ≤ j) :
    frame x (epoch n k-epoch n i+t) j = frame x t j := by
  induction k with
  | zero => simp [show i=0 by omega]
  | succ k ih =>
    by_cases eq : i=k+1
    · simp [eq]
    have z := monotone n (show i ≤ k by omega)
    rw [epoch,show epoch n k + wait n (epoch n k) - epoch n i + t =
      epoch n k-epoch n i+t+wait n (epoch n k) by omega,
      h.refresh k _ _ (by unfold lower at *;omega)]
    exact ih (by omega)

theorem Finite.history (h : Finite x n) {b : Nat} (p : b ≤ i) (a : i ≤ k)
    (t : Nat) (j : Int) (hj : lower n i ≤ j) :
    frame x (epoch n k-epoch n b+t) j = frame x (epoch n i-epoch n b+t) j := by
  have := monotone n p
  have := monotone n a
  rw [show epoch n k-epoch n b+t =
    epoch n k-epoch n i+(epoch n i-epoch n b+t) by omega]
  exact h.retains a _ _ hj

variable (w : List Bool)

theorem finite : Finite (seed w) w.length :=
  fun j hj => Fanout.blank w j (by omega)

theorem copy (a : i ≤ k) {j : Int} (g : guarded w.length i j) :
    run (seed w) (epoch w.length k) (site w.length i k+j) = seed w j := by
  let n := w.length
  have f := (finite w).history (b:=0) (Nat.zero_le i) a 0 (slot n i+j)
    (by unfold lower slot; unfold guarded at g;unfold n;omega)
  simp only [epoch,Nat.sub_zero,Nat.add_zero] at f
  have z := Fanout.left w (epoch n i) (duration n i) j g.2
  unfold frame slot at f
  unfold site slot
  unfold n at *
  rw [show ↑(epoch w.length k)+ -2*↑(epoch w.length i)+j=
    -2*↑(epoch w.length i)+j+↑(epoch w.length k) by omega,f,
    show -2*↑(epoch w.length i)+j+↑(epoch w.length i)=j-↑(epoch w.length i) by omega,z]

theorem bit (a : i ≤ k) (p : Nat) (hp : p < w.length) :
    run (seed w) (epoch w.length k) (site w.length i k+↑(Counter.tap p)) = w[p] := by
  have lt := Fanout.tap_lt hp
  exact (copy w a (j:=↑(Counter.tap p)) ⟨by omega,by omega⟩).trans (Fanout.stored w _ hp)

/-- A complete finite interval around any replica supports the same
future left-moving computation for up to half its guard length. -/
theorem local_run {a : Int} {t : Nat}
    (fits : 2*t ≤ epoch w.length i) (j : Int) (lo : 0 ≤ j)
    (hi : j < width w.length)
    (ok : ∀ r, guarded w.length i r → x (a+r) = seed w r) :
    run x t (a+j-↑t) = run (seed w) t (j-↑t) := by
  have shift (s : Nat) (b : Int) : run x s (a+b) = run (fun z => x (a+z)) s b := by
    induction s generalizing b with
    | zero => rfl
    | succ s ih =>
      rw [run,run,step,step,show a+b-1=a+(b-1) by omega,
        show a+b+1=a+(b+1) by omega,ih,ih,ih]
  rw [show a+j-↑t=a+(j-↑t) by omega,shift]
  exact light_cone (fun r l h => ok r ⟨by omega,by omega⟩)

theorem parallel (a : i ≤ k) {t : Nat} (fits : 2*t ≤ epoch w.length i)
    (j : Int) (lo : 0 ≤ j) (hi : j < width w.length) :
    run (seed w) (epoch w.length k+t) (site w.length i k+j-↑t) =
      run (seed w) t (j-↑t) := by
  rw [run_add]
  exact local_run w fits j lo hi (fun _ g => copy w a g)

theorem many (count horizon : Nat) :
    let k := 2*horizon+count
    ∀ r < count, ∀ t ≤ horizon, ∀ j : Int, 0 ≤ j → j < width w.length →
      run (seed w) (epoch w.length k+t) (site w.length (2*horizon+r) k+j-↑t) =
        run (seed w) t (j-↑t) := by
  intro k r hr t ht j lo hi
  have := large w.length (2*horizon+r)
  exact parallel w (by unfold k;omega) (by omega) j lo hi

end Rule30.Archive
