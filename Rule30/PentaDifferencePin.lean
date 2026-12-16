import Rule30.PentaDifferenceDisplay

/-! Fixing all right inputs, every left input bit has precisely one
possible footprint after one tick. The statement allows simultaneous
changes in any number of stations. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace (roll)
set_option Elab.async false

theorem outside {p q : Pair} (e : p.2=q.2) {j : Nat} (a : j≠183) (b : j≠184) :
    (patch p).testBit j=(patch q).testBit j := by
  have z : leftMask.testBit j=false := by
    rw [separate.2]
    by_cases l : j<184
    · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt l,Nat.testBit_two_pow]
      simp [Ne.symm a]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show (2:Nat)^183+2^184<2^185 by decide +kernel)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold patch
  rw [e]
  cases p.1 <;> cases q.1 <;> simp [Nat.testBit_xor,z]

theorem neighbors {p q : Pair} (e : p.2=q.2) (u : Fin 3) :
    (tick (patch p)).testBit (181+u.val)=(tick (patch q)).testBit (181+u.val) := by
  have w : ∀ a b c : Bool, ∀ j : Fin 3,
      (tick (patch (a,c))).testBit (181+j.val)=(tick (patch (b,c))).testBit (181+j.val) := by
    decide +kernel
  rw [show p=(p.1,q.2) by rw [←e]]
  exact w _ _ _ _

variable {s r : Stream}

theorem apart (e : ∀i,(s i).2=(r i).2) (j : Int)
    (u : ∀ i,j≠pin i-2 ∧ j≠pin i-1) : row s j=row r j := by
  unfold row
  dsimp only
  split
  · rfl
  rename_i a
  split
  · rfl
  rename_i b
  have z := u ((j-90).toNat/984)
  unfold pin gate edge at z
  exact outside (e _) (by omega) (by omega)

theorem collapse (e : ∀i,(s i).2=(r i).2) (j : Int) (u : ∀ i,j≠pin i) :
    run (row s) 1 j=run (row r) 1 j := by
  by_cases h : ∃ i,pin i-3≤j ∧ j<pin i
  · obtain ⟨i,a,b⟩ := h
    let k : Fin 3 := ⟨(j-pin i+3).toNat,by omega⟩
    have l : j=gate i+↑(1:Nat)+↑(181+k.val) := by unfold k;dsimp;unfold pin at *;omega
    rw [l,sample s i 1 _ (by omega),sample r i 1 _ (by omega)]
    exact neighbors (e i) k
  have g (k : Int) (l : j-1≤k) (b : k≤j+1) : row s k=row r k := by
    apply apart e
    intro i
    have c := u i
    by_cases w : pin i-3≤j ∧ j<pin i
    · exact False.elim (h ⟨i,w⟩)
    omega
  rw [run,step,run,run,step,run,g (j-1) (by omega) (by omega),g j (by omega) (by omega),
    g (j+1) (by omega) (by omega)]

theorem exactly (e : ∀i,(s i).2=(r i).2) (j : Int) :
    run (row s) 1 j=run (row r) 1 j ↔ ∀ i,j=pin i → diff (s i)=diff (r i) := by
  constructor
  · rintro h i rfl
    rwa [read,read] at h
  intro a
  by_cases u : ∃ i,j=pin i
  · obtain ⟨i,rfl⟩ := u
    rw [read,read,a _ rfl]
  exact collapse e _ (fun i h => u ⟨i,h⟩)

def set (x : Row) (i : Nat) (d : Bool) : Row :=
  fun j => if j=pin i then d else run x 1 j

theorem single (i : Nat) (e : ∀ k,k≠i → s k=r k) (a : (s i).2=(r i).2) :
    set (row s) i (diff (r i))=run (row r) 1 := by
  funext j
  rw [set]
  split
  · rename_i h;rw [h,read]
  rename_i h
  have f (k : Nat) : (s k).2=(r k).2 := by
    by_cases u : k=i
    · subst k;exact a
    rw [e _ u]
  apply (exactly f j).mpr
  intro k d
  rw [e k (by rintro rfl;contradiction)]

end Rule30.Penta.Slant.Difference
