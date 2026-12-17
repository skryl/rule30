import Rule30.ClockLimitCount

/-!
Two fixed literal blocks, one for zero and one for one. The input
letter is directly visible 789 cells below the top of its block.
Each block starts with the same phase, whatever precedes it.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave (lower width offset span skew Block field)
open ForwardLoom.Weave.Block

variable {d p q : Nat}

theorem same_phase (bs : List Block) (h : p%34=q%34) :
    lower bs p d=lower bs q d := by
  induction bs generalizing p q d with
  | nil => rfl
  | cons b bs ih =>
    rw [lower,lower]
    by_cases e : d<ForwardLoom.Weave.span b
    · rw [if_pos e,if_pos e,field,field,h]
    rw [if_neg e,if_neg e]
    apply ih
    omega

theorem first (a b : List Block) (h : d<width a) :
    lower (a++b) p d=lower a p d := by
  induction a generalizing p d with
  | nil => simp [width] at h
  | cons c a ih =>
    rw [List.cons_append,lower,lower]
    rw [width] at h
    by_cases e : d<ForwardLoom.Weave.span c
    · rw [if_pos e,if_pos e]
    rw [if_neg e,if_neg e,ih (by omega)]

theorem rest (a b : List Block) (h : width a≤d) :
    lower (a++b) p d=lower b (p+offset a) (d-width a) := by
  induction a generalizing p d with
  | nil => simp [width,offset]
  | cons c a ih =>
    rw [width] at h
    rw [List.cons_append,lower,if_neg (by omega),width,offset,
      ih (by omega),show d-ForwardLoom.Weave.span c-width a=d-(ForwardLoom.Weave.span c+width a) by omega,Nat.add_assoc]

def letter (b : Bool) (r : Nat) := lower (piece b) 17 r

set_option maxRecDepth 6000 in
theorem literal (b : Bool) : letter b 788=b := by cases b <;> decide +kernel

theorem one_block (w : List Bool) (tail : List Block) (r : Nat)
    (h : r<147312*w.length) :
    lower (program (text w)++tail) 17 r =
      letter (w[r / 147312]'(by omega)) (r%147312) := by
  induction w generalizing r with
  | nil => simp at h
  | cons b w ih =>
    rw [concat,List.append_assoc]
    rw [List.length_cons] at h
    obtain ⟨e,f⟩ := size b
    by_cases l : r<147312
    · rw [first _ _ (by omega),Nat.mod_eq_of_lt l]
      have z : (b::w)[r/147312]'(by simp;omega)=b := by
        rw [List.getElem_cons]
        simp [show r/147312=0 by omega]
      exact congrArg (fun a => letter a r) z.symm
    rw [rest _ _ (by omega),e,f,same_phase _ (q:=17) (by decide),ih _ (by omega),
      show (r-147312)%147312=r%147312 by omega]
    congr 1
    rw [List.getElem_cons,dif_neg (by omega)]
    simp [show (r-147312)/147312=r/147312-1 by omega]

theorem past (w : List Bool) (tail : List Block) (r : Nat)
    (h : 147312*w.length≤r) :
    lower (program (text w)++tail) 17 r = lower (erase::tail) 17 (r-147312*w.length) := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    rw [concat,List.append_assoc]
    rw [List.length_cons] at h ⊢
    obtain ⟨e,f⟩ := size b
    rw [rest _ _ (by omega),e,f,same_phase _ (q:=17) (by decide),ih _ (by omega),
      show r-147312-147312*w.length=r-147312*(w.length+1) by omega]

end Rule30.ClockLimit
