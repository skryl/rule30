import Rule30.PentaTollSwiftWakeStreamDigits

/-!
One unmodified finite seed supplies all requested depths. Fixed
width and fixed spacing suffice for a given depth. Each block of
2^d pairs of batches contains all d-digit assignments exactly once.
Only the leading two digits are asserted to be ordinary binary
increment in these coordinates. The higher positions have dyadic
half-period flips and arbitrary joint states.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {r : Nat → Int}

theorem Digits.firstTwo (h : Digits x r) (v : Mark x) :
    offset r 0=0 ∧ offset r 1=1 := by
  have g : Rightmost (Ruler.frame x 4) x (-1) := by
    rw [show 4=2+2 by decide,Ruler.add]
    constructor
    · rw [v.back.parallel.2,v.parallel.2,v.parallel.1]
      cases x 0 <;> cases x (-1) <;> decide
    intro i l
    by_cases e : i=0
    · rw [e,v.back.parallel.1,v.parallel.1,Bool.not_not]
    exact strict v.back.back v _ (by omega)
  have e : r 2= -1 := (h.1 2).unique g
  simp [offset,h.2,e]

theorem Digits.assign (h : Digits x r) (n lo d : Nat) (f : Nat → Bool) :
    ∃ m,lo≤m ∧ m<lo+2^d ∧ ∀ i,i<d → raw x n m (offset r i)=f i := by
  induction d with
  | zero => exact ⟨lo,by omega,by simp,fun i l => by omega⟩
  | succ d ih =>
    obtain ⟨m,l,u,g⟩ := ih
    by_cases a : raw x n m (offset r d)=f d
    · refine ⟨m,l,by rw [Nat.pow_succ];omega,fun i b => ?_⟩
      by_cases e : i=d
      · rw [e];exact a
      exact g i (by omega)
    refine ⟨m+2^d,by omega,by rw [Nat.pow_succ];omega,fun i b => ?_⟩
    by_cases e : i=d
    · rw [e,h.flip]
      exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ a
    exact (h.intact n m d (h.ordered (by omega))).trans (g i (by omega))

theorem Digits.different (h : Digits x r) (n m d : Nat) {p : Nat}
    (a : 0<p) (b : p<2^d) :
    ∃ i,i<d ∧ raw x n (m+p) (offset r i)≠raw x n m (offset r i) := by
  induction d generalizing p with
  | zero => rw [Nat.pow_zero] at b;omega
  | succ d ih =>
    rw [Nat.pow_succ] at b
    rcases Nat.lt_trichotomy p (2^d) with l|l|l
    · obtain ⟨i,v,g⟩ := ih a l
      exact ⟨i,by omega,g⟩
    · subst p
      exact ⟨d,by omega,by rw [h.flip];simp⟩
    obtain ⟨i,v,g⟩ := ih (p:=p-2^d) (by omega) (by omega)
    refine ⟨i,by omega,?_⟩
    rw [show m+p=m+(p-2^d)+2^d by omega,h.intact _ _ d (h.ordered v)]
    exact g

theorem precise (w : List Bool) :
    ∃ r,Digits (row w) r ∧ offset r 0=0 ∧ offset r 1=1 ∧
      ∀ d lo,
        let n := width w d
        (∀ i,i<d → offset r i<n) ∧
        (∀ i,i<d → raw (row w) n (lo+2^d) (offset r i)=raw (row w) n lo (offset r i)) ∧
        (∀ p,0<p → p<2^d → ∃ i,i<d ∧
          raw (row w) n (lo+p) (offset r i)≠raw (row w) n lo (offset r i)) ∧
        (∀ f : Nat → Bool,∃ m,lo≤m ∧ m<lo+2^d ∧
          ∀ i,i<d → raw (row w) n m (offset r i)=f i) := by
  obtain ⟨r,h,v⟩ := digits w
  obtain ⟨a,b⟩ := h.firstTwo (mark w)
  exact ⟨r,h,a,b,fun d lo =>
    ⟨fun _ l => v _ _ l,fun _ l => h.intact _ _ _ (h.ordered l),
      fun _ l u => h.different _ _ _ l u,fun _ => h.assign _ _ _ _⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
