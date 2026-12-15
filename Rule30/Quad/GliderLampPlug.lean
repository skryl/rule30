import Rule30.Quad.GliderBranchProgram
import Rule30.RoundTrip

/-! Seven cells convert a comparison port to opposite RightMemory
modes. The two cases present exactly the same lower seam until the
controller is ready. All higher cells beyond the port are free. -/
namespace Rule30.Quad.Glider.Lamp
open Ruler (frame add origin)
open Packet
open Courier (Below rewind)

def mark (b : Bool) := Plan.Packed.join 1 7 65 (Table.mark b)
def payload (b : Bool) := if b then 5629 else 4521

def insert (j : Int) (y : Row) :=
  rewind (fun i => (mark false).testBit (i-j).toNat) y j 8

variable {x y : Row} {j : Int} {b : Bool}

theorem known (j : Int) (y : Row) : Has (insert j y) j 29 (mark false) := by
  intro i hi
  rw [insert,Courier.rewind_high _ _ _ _ _ (by omega),show (j+↑i-j).toNat=i by omega]

theorem packed (a : Table.Port x (j+7) b) (h : Below x (insert j y) (j+7)) :
    Has x j 29 (mark b) := by
  have w : Has x j 7 65 := by
    intro i hi
    rw [h _ (by omega)]
    exact ((known j y).replace (m:=7) (b:=65) (by decide) (by decide +kernel)) i hi
  exact (w.append a).replace (by cases b <;> decide) (by cases b <;> decide +kernel)

theorem seam (a : Has x j 29 (mark b)) (t : Nat) (e : t<8) :
    Has (frame x t) j 2 (evolve (mark false) t) := by
  have eq : ∀ u : Fin 8,agree 2 (evolve (mark b) u.val) (evolve (mark false) u.val)=true := by
    cases b <;> decide +kernel
  exact (after a t (m:=2) (by omega)).replace (by decide) (eq ⟨t,e⟩)

theorem bottom (a : Has x j 29 (mark b)) (h : Below x (insert j y) j) :
    Below (frame x 8) y j := by
  have eq (t : Nat) (e : t≤8) : Below (frame x t) (frame (insert j y) t) j := by
    induction t with
    | zero => rwa [origin,origin]
    | succ t ih =>
      have f (i : Nat) (u : i<2) :=
        (seam a t e i u).symm.trans (seam (known j y) t e i u)
      rw [add,add]
      exact (((ih (by omega)).next (by simpa using f 0 (by decide))).next
        (f 1 (by decide))).tick.mono (by omega)
  exact fun i u => (eq 8 (by decide) i u).trans (Courier.rewind_low _ _ _ _ _ u)

theorem emission (a : Has x j 29 (mark b)) :
    Has (frame x 8) j 13 (payload b) :=
  (after a 8 (m:=13) (by decide)).replace (by decide) (by cases b <;> decide +kernel)

theorem ready (h : Has x (j+1) 13 (payload b)) : ReturnMemory.Out x j (!b) := by
  have e : Center.Reverse.word x (j+1) 13=payload b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<13
    · rw [Center.word_bit _ _ g]
      exact (h i g).symm
    have t := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) t),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show payload b<2^13 by cases b <;> decide) t)]
  rw [ReturnMemory.Out,Center.Cycle.Member,e]
  cases b <;> decide +kernel

theorem plug (a : Table.Port x (j+7) b) (h : Below x (insert j y) (j+7)) :
    ReturnMemory.Out (frame x 8) (j-1) (!b) ∧ Below (frame x 8) y j := by
  have c := packed a h
  refine ⟨?_,bottom c (h.mono (by omega))⟩
  exact ready (by rw [Int.sub_add_cancel];exact emission c)

end Rule30.Quad.Glider.Lamp
