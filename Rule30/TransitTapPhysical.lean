import Rule30.TransitTapMax
import Rule30.TransitPhysical

/-!
A physical exterior returning after p ticks applies the same
action to the lower cells at each pass. The three-state restrictions
apply when a sufficient power of two divides p. A single available
doubling per prescribed initial strip, with the exterior chosen
separately, suffices for all finite action coverage.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic
open Transit (X path steps data)

variable {y : X} {p h m : Nat}

theorem repeat_action (z : steps y p = y) (x : Tape) (n : Nat) :
    steps y (p*n) = y ∧ scan (path y (p*n)) x = iterate (scan (path y p)) n x := by
  induction n with
  | zero => simp [iterate,steps,path,scan]
  | succ n ih =>
    rw [Nat.mul_succ,Transit.steps_add,Transit.path_add,ih.1,z,scan_append,ih.2]
    exact ⟨rfl,rfl⟩

theorem flat_period (y : X) (d : 2^h ∣ p) (l : m ≤ 2^(h+1)) :
    Flat m (scan (path y p)) := by
  apply (flat_iff (packet _)).mpr
  apply (recorded m _).retime (h:=h) l
  rw [Transit.Integrals.path_length,Nat.mod_eq_zero_of_dvd d,Nat.zero_mod]

theorem possible (y : X) (d : 2^h ∣ p) (l : m ≤ 2^(h+1)) (x : Tape) :
    Fits m (tap (scan (path y p)) x) :=
  fits (packet _) (flat_period y d l) x

theorem registered (z : steps y p = y) (m : Nat) (x : Tape) (k i : Nat) (lt : i<m) :
    run (Transit.seed m y x) (p*k) (↑(p*k)-(i:Int)) =
      iterate (scan (path y p)) k x i := by
  rw [Transit.register m y x (p*k) i lt,(repeat_action z x k).2]

theorem first_pass (z : steps y p = y) (m : Nat) (x : Tape) :
    let n := period (scan (path y p)) x m
    (∀ i : Nat, i<m → run (Transit.seed m y x) (p*n) (↑(p*n)-(i:Int)) = x i) ∧
    ∀ k, k<n → (∀ i : Nat, i<m →
      run (Transit.seed m y x) (p*k) (↑(p*k)-(i:Int)) = x i) → k=0 := by
  dsimp only
  constructor
  · intro i lt
    rw [registered z _ _ _ _ lt]
    exact returns (packet _) x m i lt
  intro k lt e
  apply first (packet (path y p)) _ lt
  intro i hi
  rw [← registered z m x k i hi]
  exact e _ hi

def Available : Prop :=
  ∀ m (x : Tape), ∃ (y : X) (p : Nat), steps y p = y ∧ tap (scan (path y p)) x m = true

theorem enough (a : Available) : Transit.ReturnFlip := by
  intro m w
  let x : Tape := fun i => if i<m then Transit.reversed m w i else false
  obtain ⟨y,p,z,g⟩ := a m x
  let k := period (scan (path y p)) x m
  have q : steps y (p*k) = y ∧
      scan (path y (p*k)) x = iterate (scan (path y p)) k x := repeat_action z x k
  have c : Transit.cons false (data m x y) = data (m+1) x y := by
    apply Subtype.ext
    funext i
    cases i with
    | zero => simp [Transit.cons,data,x]
    | succ i =>
      simp only [Transit.cons,data,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
      by_cases h : i<m
      · rw [if_pos h,if_pos h,show m-0-(i+1)=m-1-i by omega]
      rw [if_neg h,if_neg h]
  refine ⟨data m x y,p*k,Transit.data_agree (fun _ hi => (if_pos hi).symm) y,?_,?_⟩
  · rw [Transit.steps_data,q.1,q.2]
    apply Subtype.ext
    funext i
    by_cases h : i<m
    · have e := returns (packet (path y p)) x m (m-1-i) (by omega)
      simp only [data,if_pos h,e,k]
    simp only [data,if_neg h]
  rw [c,Transit.steps_data,q.2]
  have e : iterate (scan (path y p)) k x m = true := by
    rw [tap,show x m = false by simp [x],Bool.xor_false] at g
    exact g
  simp only [data,if_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel,Nat.sub_zero,e]

theorem available_physical (a : Available) : Transit.Physical := (enough a).physical

end Rule30.Controlled.Exact.Lift
