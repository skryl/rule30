import Rule30.PentaTwinProgram

/-! Each program label and the special halt code use 57 symbols. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Symbol Cell Packet
variable {Q : Type}

def places (r : Bool) := [some (edge r)] ++ Counter.letters.map (some ∘ val r)
def cells := none :: (places false ++ places true)
def packets := cells.map one ++
  [pair false false,pair false true,pair true false,pair true true]

def page (i : Code Q) : Word Q :=
  stems i false cells ++ stems i true cells ++ seeds i false packets ++ seeds i true packets ++
    [rim i false,rim i true,latch i,answer i false,answer i true]

def codes (n : Nat) := none :: List.ofFn (fun j : Fin n => some j)
def alphabet (n : Nat) := (codes n).flatMap page

theorem member {n : Nat} (a : Symbol (Fin n)) : a ∈ alphabet n := by
  have h (c : Option Cell) : c ∈ cells := by
    cases c with
    | none => decide
    | some c =>
      cases c with
      | val r d => cases r <;> cases d <;> decide
      | edge r => cases r <;> decide
  have k (u : Packet) : u ∈ packets := by
    cases u with
    | one c => exact List.mem_append_left _ (List.mem_map.mpr ⟨c,h c,rfl⟩)
    | pair r b => cases r <;> cases b <;> decide
  have d (i : Code (Fin n)) : i ∈ codes n := by
    cases i with
    | none => exact List.mem_cons_self
    | some j => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  apply List.mem_flatMap.mpr
  cases a with
  | stem i b c =>
    refine ⟨i,d i,?_⟩
    cases b <;> simp [page,stems,h]
  | seed i b u =>
    refine ⟨i,d i,?_⟩
    cases b <;> simp [page,seeds,k]
  | rim i b =>
    refine ⟨i,d i,?_⟩
    cases b <;> simp [page]
  | latch i => exact ⟨i,d i,by simp [page]⟩
  | answer i b =>
    refine ⟨i,d i,?_⟩
    cases b <;> simp [page]

theorem alphabet_length (n : Nat) : (alphabet n).length = 57*(n+1) := by
  have h (s : List (Code (Fin n))) : (s.flatMap page).length = 57*s.length := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.flatMap_cons,List.length_append,show (page i).length=57 by rfl,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [alphabet,h,codes,List.length_cons,List.length_ofFn]

end Rule30.Penta.Twin
