import Rule30.BlankCodeRule
import Rule30.CenterLift

/-!
A periodic seed of spatial period coprime to three cannot become
uniform unless it was already uniform. For general seeds we also
use the period bound on preimages of the blank row.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

def Period (x : Row) (n : Nat) := ∀j : Int, x j=x (j+↑n)

theorem Period.times (h : Period x n) (k : Nat) : Period x (n*k) := by
  induction k with
  | zero => intro i;simp
  | succ k ih =>
    intro i
    rw [Nat.mul_succ,Int.natCast_add,←Int.add_assoc,← h,← ih]

theorem Period.next (h : Period x n) : Period (step x) n := by
  intro j
  rw [step,step,show j+↑n-1=j-1+↑n by omega,show j+↑n+1=j+1+↑n by omega,
    ←h (j-1),←h j,←h (j+1)]

theorem Period.run (h : Period x n) (t : Nat) : Period (Rule30.run x t) n := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem Period.one (h : Period x 1) : ∃a, x=uniform a := by
  refine ⟨x 0,?_⟩
  funext j
  change x j=x 0
  by_cases p : 0≤j
  · simpa [Int.toNat_of_nonneg p] using (h.times j.toNat 0).symm
  · simpa [Int.toNat_of_nonneg (show 0≤ -j by omega),show j+ -j=0 by omega] using (h.times (-j).toNat j)

theorem Period.reduce (h : Period x n) (p : Period x 3) (nd : ¬3∣n) : Period x 1 := by
  intro j
  have e := Nat.mod_add_div n 3
  have l : n=1+3*(n/3) ∨ n=2+3*(n/3) := by omega
  rcases l with l|l
  · rw [h j,l,Int.natCast_add,←Int.add_assoc,←p.times (n/3)]
  · have a := h (j+1)
    rw [l,Int.natCast_add,←Int.add_assoc,←p.times (n/3),show j+1+↑(2:Nat)=j+↑(3:Nat) by omega,
      ←p j] at a
    exact a.symm

theorem prev (q : step x=uniform a) : Period x 3 := by
  have local3 : ∀ h i j k l m v : Bool, localRule h i j=v → localRule i j k=v →
      localRule j k l=v → localRule k l m=v → h=k := by decide +kernel
  have e (j : Int) : localRule (x j) (x (j+1)) (x (j+2))=a := by
    have s := congrFun q (j+1)
    rw [step,Int.add_sub_cancel,uniform,show j+1+1=j+2 by omega] at s
    exact s
  intro j
  apply local3 _ _ _ _ (x (j+4)) (x (j+5)) _ (e j)
  · simpa [Int.add_assoc] using e (j+1)
  · simpa [Int.add_assoc] using e (j+2)
  · simpa [Int.add_assoc] using e (j+3)

theorem Period.constant (h : Period x n) (nd : ¬3∣n) {a : Bool}
    (q : Rule30.run x t=uniform a) : ∃b, x=uniform b := by
  induction t generalizing a with
  | zero => exact ⟨a,q⟩
  | succ t ih =>
    obtain ⟨b,e⟩ := ((h.run t).reduce (prev q) nd).one
    exact ih e

theorem dyadic (n : Nat) : ¬ 3∣2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

theorem blank_period (e : run x t=uniform false) : Period x (3*2^((t+1)/2)) := by
  intro j
  exact Center.Lift.blank (x:=x) (a:=j) (b:=j) (t:=t)
    (fun i _ _ => by rw [e];rfl) j (by omega) (by omega)

end Rule30.BlankCode
