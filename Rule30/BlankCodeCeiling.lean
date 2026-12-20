import Rule30.BlankCodeRead

/-!
The analogous thirteen-site scan has only two possible words
with a zero final carry. Their allowable spacings have fixed
residues. There are 96 candidate words, since only three
leading bytes can occur.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Back
set_option Elab.async false

def option (i : Fin 3) (j : Fin 32) := [19,123,251][i.val]?.getD 0+256*j.val

def result (w g : Nat) := scan 7 w 13 (scan 7 0 g (scan 7 w 13 0))

def passes (w g : Nat) := (w=2939 ∧ g%3=0) ∨ (w=7291 ∧ g%6=5)

instance (w g : Nat) : Decidable (passes w g) := by unfold passes;infer_instance

set_option maxHeartbeats 10000000 in
theorem ceiling (i : Fin 3) (j : Fin 32) :
    let z := scan 7 (option i j) 13 0
    scan 7 0 29 z=scan 7 0 23 z := by
  revert i j
  decide +kernel

-- Split the finite check by leading byte and the two highest
-- suffix bits. This keeps the kernel reduction cache small.
def family (i : Fin 3) (k : Fin 4) :=
  ∀j : Fin 8, ∀g : Fin 29,
    let w := option i ⟨8*k.val+j.val,by omega⟩
    result w g.val=0 → passes w g.val

set_option maxHeartbeats 3000000

private theorem group00 : family 0 0 := by unfold family;decide +kernel
private theorem group01 : family 0 1 := by unfold family;decide +kernel
private theorem group02 : family 0 2 := by unfold family;decide +kernel
private theorem group03 : family 0 3 := by unfold family;decide +kernel
private theorem group10 : family 1 0 := by unfold family;decide +kernel
private theorem group11 : family 1 1 := by unfold family;decide +kernel
private theorem group12 : family 1 2 := by unfold family;decide +kernel
private theorem group13 : family 1 3 := by unfold family;decide +kernel
private theorem group20 : family 2 0 := by unfold family;decide +kernel
private theorem group21 : family 2 1 := by unfold family;decide +kernel
private theorem group22 : family 2 2 := by unfold family;decide +kernel
private theorem group23 : family 2 3 := by unfold family;decide +kernel

theorem families (i : Fin 3) (k : Fin 4) : family i k := by
  have a : i=0 ∨ i=1 ∨ i=2 := by omega
  have b : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl
  · exact group00
  · exact group01
  · exact group02
  · exact group03
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group20
  · exact group21
  · exact group22
  · exact group23

theorem finiteTest (i : Fin 3) (j : Fin 32) (g : Fin 29) :
    let w := option i j
    result w g.val=0 → passes w g.val := by
  let k : Fin 4 := ⟨j.val/8,by omega⟩
  let r : Fin 8 := ⟨j.val%8,by omega⟩
  have eq : (⟨8*k.val+r.val,by omega⟩ : Fin 32)=j := by
    apply Fin.ext
    simp only [k,r]
    omega
  have ok := families i k r g
  rwa [eq] at ok

end Back

end Rule30.BlankCode
