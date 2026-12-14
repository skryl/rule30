import Rule30.ForwardBorrowCausal

/-!
One chronological visit to every pair. The first write on a new pair
coincides with the conditional update of its predecessor. The timing
depends only on indices. Every later choice of the initial sweep
gives another chronological pass through the same records.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script toggle select)

def rawDate (n i : Nat) := stamp (n+3*i) i+6
def firstDate (n i : Nat) := stamp (n+3*i+1) i+4
def loadDate (n i : Nat) := stamp (n+3*i+2) i+3

theorem times (n i : Nat) :
    rawDate n i<firstDate n i ∧ firstDate n i<loadDate n i ∧ loadDate n i<rawDate n (i+1) := by
  have u : i≤n+3*i := by omega
  have v : i≤n+3*i+1 := by omega
  have w : i≤n+3*i+2 := by omega
  have a := chronology (show n+3*i<n+3*i+1 by omega) u v
  have b := chronology (show n+3*i+1<n+3*i+2 by omega) v w
  have c := chronology (m:=n+3*(i+1)) (by omega) w (show i+1≤n+3*(i+1) by omega)
  unfold rawDate firstDate loadDate
  omega

theorem later {n m : Nat} (i : Nat) (a : n<m) : rawDate n i<rawDate m i := by
  have := chronology (show n+3*i<m+3*i by omega) (show i≤n+3*i by omega) (show i≤m+3*i by omega)
  unfold rawDate;omega

theorem overlap (n i : Nat) :
    rawDate n (i+1)=stamp (n+3*i+3) i+2 ∧
    firstDate n (i+1)=stamp (n+3*i+4) i := by
  have z (m : Nat) (u : i+1≤m) : stamp m (i+1)+4=stamp m i := by
    have := window u
    have := window (show i≤m by omega)
    omega
  rw [rawDate,firstDate,show n+3*(i+1)=n+3*i+3 by omega,show n+3*i+3+1=n+3*i+4 by omega]
  have := z (n+3*i+3) (by omega)
  have := z (n+3*i+4) (by omega)
  omega

def input (x : Tape) (n i : Nat) := read (atTime x (loadDate n i)) (port i)
def result (x : Tape) (n i : Nat) := read (atTime x (firstDate n (i+1))) (port i)
def signal (x : Tape) (n i : Nat) := atTime x (firstDate n i) (port i+2)

variable (h : Pair) (p : Script) (n i : Nat)

theorem before_write :
    read (atTime (seed h p) (rawDate n i)) (port i)=invert (p i) :=
  raw_row h p (show i≤n+3*i by omega)

theorem visit : First (atTime (seed h p) (firstDate n i)) i (address h p i) (p i) :=
  first_row h p (show i≤n+3*i+1 by omega)

theorem both : Both (atTime (seed h p) (loadDate n i)) i (address h p i) (p i) :=
  loaded_row h p (show i≤n+3*i+2 by omega)

theorem passing :
    read (atTime (seed h p) (rawDate n (i+1))) (port i)=middle (address h p i) (p i) := by
  rw [(overlap n i).1]
  exact middle_row h p (show i≤n+3*i+3 by omega)

theorem finish_write :
    Output (atTime (seed h p) (firstDate n (i+1))) (port i) (address h p i) (p i) := by
  rw [(overlap n i).2]
  exact output_row h p (show i≤n+3*i+4 by omega)

theorem measured : input (seed h p) n i=p i := (both h p n i).data

theorem seen : signal (seed h p) n i=address h p i := (visit h p n i).marker

theorem counted : result (seed h p) n i=update (address h p i) (p i) :=
  (finish_write h p n i).data

theorem incoming :
    signal (seed h p) n (i+1)=select (signal (seed h p) n i) (input (seed h p) n i) := by
  rw [seen,seen,measured,decision]

theorem high (a : (p i).b=false) :
    signal (seed h p) n (i+1)=(result (seed h p) n i).b := by
  rw [seen,decision,counted,← (repeat_write _ _).2,from_high _ _ _ a,(repeat_write _ _).1]

/-- The linked operation expressed only in physical readings. -/
theorem sequence :
    let x := seed h p
    let s := signal x n i
    let d := input x n i
    let u := read (atTime x (firstDate n i)) (port i)
    let w := read (atTime x (rawDate n (i+1))) (port i)
    let v := result x n i
    u=toggle s (read (atTime x (rawDate n i)) (port i)) ∧
    d=toggle (!s) u ∧ w=middle s d ∧ v=toggle s w ∧ v=update s d ∧
    signal x n (i+1)=select s u ∧ signal x n (i+1)=select s d ∧
    atTime x (firstDate n (i+1)) (port i+53)=signal x n (i+1) := by
  dsimp only
  rw [incoming,seen,measured,(visit h p n i).data,before_write,passing,counted,
    (finish_write h p n i).sent]
  exact ⟨rfl,(paired _ _).2.1.symm,rfl,(repeat_write _ _).1.symm,rfl,
    (paired _ _).2.2.symm,rfl,rfl⟩

end Rule30.Twin.Dual.Borrow
