import Rule30.DrumEastLampBranchProgram

/-! Seven slots implement any ordered pair of binary shifts selected
by a fresh bit. Each recipe reads at most two literal copies of that
bit. Ordinary gate 6 remains available as a unique output marker. -/
namespace Rule30.DrumEast.Lamp.Branch
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 12000000

def word (lo hi : Gate.Op) (i : Nat) := (recipes lo >>> (35*hi.val+5*i))%32

def simulate (lo hi : Gate.Op) (d : Bool) (q : Pair) : Nat → Pair
  | 0 => q
  | i+1 => step (word lo hi i) d (simulate lo hi d q i)

def reads (lo hi : Gate.Op) : Nat → Nat
  | 0 => 0
  | i+1 => reads lo hi i + if word lo hi i<16 then 0 else 1

abbrev Correct (lo : Gate.Op) := ∀hi : Gate.Op,
  (∀i : Fin 7,word lo hi i.val<20 ∧ word lo hi i.val≠6) ∧ reads lo hi 7≤2 ∧
  ∀d a b,simulate lo hi d (a,b) 7=(b,Gate.result (if d then hi else lo) a b)

theorem certified : ∀lo,Correct lo
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 10 => by decide +kernel
  | 11 => by decide +kernel
  | 12 => by decide +kernel
  | 13 => by decide +kernel
  | 14 => by decide +kernel
  | 15 => by decide +kernel
  | ⟨_+16,h⟩ => by omega

theorem noBoundary (lo hi : Gate.Op) {i : Nat} (l : i<7) :
    word lo hi i≠6 := ((certified lo hi).1 ⟨i,l⟩).2

/-- This uses the same seven opcodes for both choices and all four old
states. Only the literal argument of the conditional slots varies. -/
theorem shift {p : Program} {j : Nat} {lo hi : Gate.Op} {d : Bool}
    (h : ∀i,i<7 → p (j+i)=(word lo hi i,d)) (a b : Bool) :
    let q := state p a b j
    state p a b (j+7)=(q.2,Gate.result (if d then hi else lo) q.1 q.2) := by
  have run (i : Nat) (l : i≤7) :
      state p a b (j+i)=simulate lo hi d (state p a b j) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc,state,h i (by omega),ih (by omega),simulate]
  rw [run 7 (by decide)]
  exact (certified lo hi).2.2 d _ _

end Rule30.DrumEast.Lamp.Branch
