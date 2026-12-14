import Rule30.TransitBurstAccess

/-!
The clock is detectable on the row, including rows between operations.
It tests only the finite program field above the four operands.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add origin)

def sign (x : Row) := !x 5

def Mark (x : Row) := ∀ j : Fin width, 4≤j.val →
  x j.val=(rail (sign x)).testBit (j.val-4)

instance (x : Row) : Decidable (Mark x) := by unfold Mark;infer_instance

private def Upper (x : Row) (s : Bool) := ∀ j≥(4:Int),
  x j=(rail s).testBit (j-4).toNat

private theorem header {p : Port} {x : Row} (h : p.Live x) : Upper x p.s := by
  intro j hj
  rw [h _ (by omega),← p.header,Nat.testBit_shiftRight,
    show (j+↑(0:Nat)).toNat=4+(j-4).toNat by omega]

namespace Upper
variable {x : Row} {s : Bool} (h : Upper x s)
include h

private theorem phase : sign x=s := by
  rw [sign,h 5 (by decide)]
  cases s <;> decide

private theorem mark : Mark x := by
  intro j u
  rw [h _ (by omega),h.phase,show (↑j.val-(4:Int)).toNat=j.val-4 by omega]

private theorem same {y : Row} (a : ∀ j≥(4:Int), y j=x j) : Upper y s :=
  fun j u => (a j u).trans (h _ u)

private theorem next : Upper (frame x 128) (!s) := by
  let z := State.input s false false false 0
  have a : Upper z.seed s := header z.prepare.live
  have b : Upper (frame z.seed 128) (!s) := by
    rw [z.execute]
    exact header z.step.prepare.live
  exact b.same (Ruler.same (fun j u => (h j u).trans (a j u).symm) 128)

private theorem copies {t : Nat} (a : Upper (frame x t) s) (n : Nat) :
    Upper (frame x (t*n)) s := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];exact h
  | succ n ih =>
    rw [Nat.mul_succ,add]
    exact a.same (Ruler.same (fun j u => (ih j u).trans (h j u).symm) t)

private theorem minimal {t : Nat} (a : Upper (frame x t) s) : 256 ∣ t := by
  by_cases z : t=0
  · rw [z];exact Nat.dvd_zero _
  obtain ⟨i,m,e⟩ := Ruler.decompose t (by omega)
  by_cases d : 8≤i
  · rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 d) (Nat.dvd_mul_right _ _)
  have c : Upper (frame x 256) s := by
    rw [show 256=128+128 by decide,add]
    simpa using h.next.next
  have l := h.copies c m
  have r := h.copies a (2^(7-i))
  have k : t*2^(7-i)=256*m+128 := by
    rw [e,Nat.mul_right_comm,← Nat.pow_add,show i+(7-i)=7 by omega]
    omega
  rw [k,add] at r
  have v := l.next.phase.symm.trans r.phase
  cases s <;> contradiction

private theorem divides {t : Nat} {d : Bool} (a : Upper (frame x t) d) : 128 ∣ t := by
  by_cases z : d=s
  · subst d
    exact Nat.dvd_trans (by decide : 128∣256) (h.minimal a)
  have q := a.next
  rw [← add,show (!d)=s by cases s <;> cases d <;> simp_all] at q
  have k := h.minimal q
  omega

end Upper

namespace State
variable (x : State)

private theorem right (t : Nat) : ∀ j≥(width:Int), frame x.seed t j=false := by
  induction t with
  | zero =>
    rw [origin]
    exact fun j h => x.finite (.inr h)
  | succ n ih =>
    intro j hj
    rw [add]
    change localRule (frame x.seed n (j+1-1)) (frame x.seed n (j+1))
      (frame x.seed n (j+1+1))=false
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

/-- The exact gate clock without the initial state or time as a parameter
to the detector. -/
theorem clock (t : Nat) : Mark (frame x.seed t) ↔ 128 ∣ t := by
  constructor
  · intro v
    let y := frame x.seed t
    have u : Upper y (sign y) := by
      intro j hj
      by_cases a : j<width
      · have z := v ⟨j.toNat,by omega⟩ (by simp;omega)
        rw [show (j-4).toNat=j.toNat-4 by omega]
        simpa only [Int.toNat_of_nonneg (show 0≤j by omega)] using z
      rw [show y j=false from x.right t _ (by omega)]
      have k : ∀ d : Bool, rail d<2^(width-4) := by decide +kernel
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (k _)
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    exact (header x.prepare.live).divides u
  rintro ⟨n,rfl⟩
  rw [trajectory]
  exact (header (x.iter n).prepare.live).mark

end State
end Rule30.Transit.Burst
