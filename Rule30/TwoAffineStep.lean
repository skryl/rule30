import Rule30.TwoAffineLine

/-! One ordinary instruction on families with fixed zero tests. -/
namespace Rule30.Two.Affine
set_option Elab.async false

variable {Q : Type} {c : Nat → Config Q} {x y : Nat → Nat}

theorem Family.make (q : Q) (a : Line x) (b : Line y) :
    Family (fun n => (⟨q,x n,y n⟩ : Config Q)) := ⟨fun _ => rfl,a,b⟩

theorem advance (p : Q → Instr Q) (pc : ∀ n, (c n).pc=(c 0).pc)
    (x : Regular (fun n => (c n).x)) (y : Regular (fun n => (c n).y)) :
    Family (fun n => step p (c n)) := by
  cases e : p (c 0).pc with
  | halt =>
    have a : (fun n => step p (c n))=c := by
      funext n
      rw [step,pc n,e]
    rw [a]
    exact ⟨pc,x.line,y.line⟩
  | incX q =>
    have a : (fun n => step p (c n))=(fun n => (⟨q,(c n).x+1,(c n).y⟩ : Config Q)) := by
      funext n
      rw [step,pc n,e]
    rw [a]
    exact Family.make q (x.line.plus (Line.constant 1)) y.line
  | incY q =>
    have a : (fun n => step p (c n))=(fun n => (⟨q,(c n).x,(c n).y+1⟩ : Config Q)) := by
      funext n
      rw [step,pc n,e]
    rw [a]
    exact Family.make q x.line (y.line.plus (Line.constant 1))
  | decX q r =>
    by_cases h : (c 0).x=0
    · have a : (fun n => step p (c n))=(fun n => (⟨r,(c n).x,(c n).y⟩ : Config Q)) := by
        funext n
        simp only [step,pc n,e,if_pos ((x.fixed n).mpr h)]
      rw [a]
      exact Family.make r x.line y.line
    have a : (fun n => step p (c n))=(fun n => (⟨q,(c n).x-1,(c n).y⟩ : Config Q)) := by
      funext n
      simp only [step,pc n,e,if_neg (mt (x.fixed n).mp h)]
    rw [a]
    exact Family.make q (x.line.pred h) y.line
  | decY q r =>
    by_cases h : (c 0).y=0
    · have a : (fun n => step p (c n))=(fun n => (⟨r,(c n).x,(c n).y⟩ : Config Q)) := by
        funext n
        simp only [step,pc n,e,if_pos ((y.fixed n).mpr h)]
      rw [a]
      exact Family.make r x.line y.line
    have a : (fun n => step p (c n))=(fun n => (⟨q,(c n).x,(c n).y-1⟩ : Config Q)) := by
      funext n
      simp only [step,pc n,e,if_neg (mt (y.fixed n).mp h)]
    rw [a]
    exact Family.make q x.line (y.line.pred h)

end Rule30.Two.Affine
