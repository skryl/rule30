import Rule30.ForwardLoomProbeCourse

/-! The reference column has no double zero at any time. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Seam (gapAt doubleLow adjacent)

def Blank (x : Row) (t : Nat) := ∀j<t,¬gapAt x j

theorem Blank.prepend {x : Row} {t : Nat} (a : x 0=true)
    (f : Blank (run x 1) t) : Blank x (t+1) := by
  intro j l
  cases j with
  | zero => exact fun e => Bool.false_ne_true (e.1.symm.trans a)
  | succ j =>
    have u := f j (by omega)
    rw [gapAt,←run_add,←run_add,show 1+j=j+1 by omega,
      show 1+(j+1)=j+1+1 by omega] at u
    exact u

theorem quiet (r x : Nat) (p : Rail) : Blank (board (course r x) x p) (2*r) := by
  intro j l g
  exact Bool.false_ne_true ((adjacent g).symm.trans (high r x p (j/2) (by omega)))

theorem skip (r x : Nat) (p : Rail) (b : Bool) :
    Blank (board (route r b x) x p) (stop r b) ∧
      Cleared (run (board (route r b x) x p) b.toNat) r := by
  cases b with
  | false => exact ⟨quiet r x p,clears r x p⟩
  | true =>
    rw [route,if_pos rfl,Bool.toNat_true,next]
    exact ⟨Blank.prepend (first _ _ _ _) (by rw [next];exact quiet _ _ _),clears _ _ _⟩

theorem stays (x : Nat) (n : Nat) :
    ∀i : Int,i≤0 → run (build settle x) n i=decide (i%2=0) := by
  induction n with
  | zero =>
    intro i l
    rw [run,build,if_pos l,settle,endClock]
    simp only [decide_eq_decide];omega
  | succ n ih =>
    intro i l
    rw [run,step,ih _ (by omega),ih _ l]
    by_cases e : i%2=0
    · rw [show (i-1)%2=1 by omega,e]
      rfl
    rw [show i%2=1 by omega,show (i-1)%2=0 by omega,
      ih _ (by omega),show (i+1)%2=0 by omega]
    rfl

theorem always (w : Bits) (x t : Nat) (l : w.length≤t) : run (board w x settle) t 0=true := by
  rw [show t=w.length+(t-w.length) by omega,run_add,follows,stays _ _ _ (by decide)]
  rfl

end Rule30.ForwardLoom.Probe
