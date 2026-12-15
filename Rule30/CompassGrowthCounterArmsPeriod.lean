import Rule30.CompassGrowthCounterArmsPath

/-!
One full stable round determines all later outcomes. This bound
uses the two input amounts and word length, independently of the
actual instruction sequence and of every branch selected.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms

def stable (k : Nat) (m : Money) := bound k m*(k+1)
def count (k : Nat) (m : Money) := limit k m+1

variable {k : Nat} {p : Program k} {m : Money} {t i : Nat}

theorem ends : limit k m=stable k m+(k+1) := by rw [limit,Nat.succ_mul,stable]

theorem Valid.le (h : Valid p) {i j : Nat} (l : i≤j) : used p i≤used p j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases a : j+1=i
    · rw [a];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (h.monotone j)

theorem Valid.accumulated (h : Valid p) (n : Nat) : n≤used p (n*(k+1)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have a := h.le (i:=n*(k+1)+1) (j:=(n+1)*(k+1)) (by rw [Nat.succ_mul];omega)
    rw [h.plus,entry,h.guard,if_pos rfl] at a
    omega

theorem Valid.spent (h : Valid p) (a : stable k m≤i) : m.x<used p i := by
  have d := Nat.le_trans (h.accumulated (bound k m)) (h.le a)
  unfold bound at d
  omega

theorem Valid.retains (h : Valid p) (a : stable k m≤i) : transition p m i false=false := by
  have d := h.spent (i:=i+1) (by omega : stable k m≤i+1)
  simp [transition,d]

theorem echo (p : Program k) (l : limit k m≤i) :
    transition p m i true=transition p m (i-(k+1)) true := by
  obtain ⟨a,b⟩ := repeats (ops p true) m i l
  simp only [transition,route,test,a,b,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false]

namespace Start
variable (s : Start p m t)
include s

theorem initial : t≤stable k m := s.early

theorem holds (v : Bool) {j : Nat} (l : stable k m≤i) (r : i≤j)
    (e : label (path p m t v i)=false) : label (path p m t v j)=false := by
  have a := s.initial
  induction j with
  | zero => rw [show 0=i by omega];exact e
  | succ j ih =>
    by_cases b : j+1=i
    · rw [b];exact e
    rw [s.connection v (by omega),ih (by omega),s.valid.retains (by omega)]

theorem stays (v : Bool) (g : label (path p m t v (limit k m))=true)
    (a : stable k m≤i) : label (path p m t v i)=true := by
  have d := s.initial
  have e := ends (k:=k) (m:=m)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i≤limit k m
    · cases h : label (path p m t v i)
      · have f := s.holds v a l h
        rw [g] at f
        contradiction
      rfl
    cases i with
    | zero => omega
    | succ i =>
      have w := ih i (by omega) (by omega)
      have f := ih (i-(k+1)+1) (by omega) (by omega)
      rw [s.connection v (by omega),ih _ (by omega) (by omega)] at f
      rw [s.connection v (by omega),w,echo p (by omega)]
      exact f

end Start
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
