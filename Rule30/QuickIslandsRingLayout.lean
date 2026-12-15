import Rule30.QuickIslandsRingExact

/-! The whole left controller is installed inside a linear-size
patch with a shared 816-cell background. -/
namespace Rule30.Quick.Islands.Ring.Tag
open Decade (Rail)

def width (w : Tape) := 3608+34560*(5*w.length+3)
def anchor (w : Tape) : Int := 1-↑(width w)

private theorem feed {r : Rail} {a : Nat} (h : Aligned r a) (o : Op) :
    Aligned (o.west r) (a+34560) := by
  rw [Op.west,before,Islands.span]
  exact h.extend _ _ _

private theorem scan {r : Rail} {a : Nat} (h : Aligned r a) (j : Nat) (w : Tape) :
    Aligned (direct j w r) (a+34560*(w.length+1)) := by
  induction w generalizing j with
  | nil => exact feed h _
  | cons b w ih =>
    rw [direct,List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    exact feed (ih _) _

theorem padded (w : Tape) : Aligned (controller w) (width w) := by
  have a := joined (body w)
  rw [patch,body,batch_length] at a
  have b := occupy_aligned w (a.select (keep w))
  have c := feed (scan b 0 w) (toggle true)
  rw [show width w=3608+34560*(3*w.length)+34560+34560*w.length+
      34560*(w.length+1)+34560 by unfold width;omega]
  exact c

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 816 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start := anchor
  data w := List.ofFn fun i : Fin (width w+10) => start w (anchor w+↑i.val)

theorem western (w : Tape) (j : Nat) :
    start w (-↑(j+width w))=background j := by
  rw [start,Decade.west]
  exact padded w j

theorem eastern (w : Tape) (j : Nat) :
    start w (1+↑j)=(0x2a8:Nat).testBit j := by rw [start,Decade.east,sample];rfl

set_option maxRecDepth 5000 in
theorem encoded (w : Tape) : code.row w=start w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<anchor w
  · rw [if_pos (show i<code.start w from lo)]
    let j := (anchor w-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+width w) by unfold j;unfold anchor at *;omega,western]
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=width w+10 := by simp only [code,List.length_ofFn]
  have s : code.start w=anchor w := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show anchor w+↑(i-anchor w).toNat=i by omega]
  next h =>
    rw [l,s] at h
    obtain ⟨j,rfl,a⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := by
      unfold anchor at lo h
      exact ⟨(i-1).toNat,by omega,by omega⟩
    rw [eastern,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
      (Nat.pow_le_pow_right (by decide) a))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

end Rule30.Quick.Islands.Ring.Tag
