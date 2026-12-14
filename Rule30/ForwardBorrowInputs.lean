import Rule30.ForwardBorrowCounter

/-!
Two independent lists of bits with the low bit first. Each input
pair has one free data bit and one set bit. The single trigger
separates the lists. The remaining pairs are all automatic relays.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script installed)

def digits (v : List Bool) : List Pair := v.map (fun b => ⟨b,true⟩)
def layout (v w : List Bool) := digits v ++ trigger :: digits w
def script (v w : List Bool) := installed (layout v w)
def enable : Pair := ⟨false,false⟩

def value : List Bool → Nat
  | [] => 0
  | b::v => b.toNat+2*value v

def Stores (p : Script) (i : Nat) (v : List Bool) :=
  ∀ j,∀ h : j<v.length,p (i+j)=⟨v[j],true⟩

variable {p : Script} {i : Nat} {v w : List Bool}

theorem Stores.guard (a : Stores p i v) : Guard p i v.length := by
  intro j l u
  have h := a (j-i) (by omega)
  rw [Nat.add_sub_of_le l] at h
  rw [h]

theorem Stores.value_eq (a : Stores p i v) : word p i v.length=value v := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    have z : p i=⟨b,true⟩ := a 0 (by simp)
    have t : Stores p (i+1) v := by
      intro j u
      rw [show i+1+j=i+(j+1) by omega,a _ (by simp [u])]
      rfl
    rw [List.length_cons,word,z,ih t,value]

variable (v w : List Bool)

theorem source : Stores (script v w) 0 v := by
  intro j a
  rw [Nat.zero_add,script,layout,Storage.holds _ _ (by simp [digits] <;> omega),
    List.getElem_append_left (by simp [digits,a])]
  simp [digits]

theorem gate_slot : script v w v.length=trigger := by
  rw [script,layout,Storage.holds _ _ (by simp [digits] <;> omega),
    List.getElem_append_right (by simp [digits])]
  simp [digits]

theorem target : Stores (script v w) (v.length+1) w := by
  intro j a
  rw [script,layout,Storage.holds _ _ (by simp [digits] <;> omega),
    List.getElem_append_right (by simp [digits];omega)]
  simp only [show v.length+1+j-(digits v).length=j+1 by simp [digits];omega]
  simp [digits]

theorem automatic (j : Nat) (a : v.length+1+w.length≤j) :
    script v w j=Storage.blank :=
  Storage.ended _ _ (by simp [layout,digits];omega)

theorem full_target (k : Nat) : Guard (script v w) (v.length+1) k := by
  intro j b _
  by_cases a : v.length+1+w.length≤j
  · rw [automatic v w j a];rfl
  exact (target v w).guard _ b (by omega)

theorem two_words (n : Nat) (a : 0<w.length) :
    let x := seed enable (script v w)
    let j := v.length+1
    word (input x n) 0 v.length=value v ∧ word (input x n) j w.length=value w ∧
    (alarm x n v.length=true ↔ value v=0) ∧
    (alarm x n v.length=true ↔ word (result x n) 0 v.length+1=2^v.length) ∧
    (word (result x n) j w.length=value w ↔ value v=0) ∧
    (value v=0 → ∀ r,j≤r → r<j+w.length → result x n r=input x n r) ∧
    (value v≠0 → word (result x n) j w.length+1=value w+2^w.length*borrow x n (j+w.length)) := by
  let p := script v w
  have f : signal (seed enable p) n 0=false := (seen _ _ _ _).trans rfl
  have t : p (0+v.length)=trigger := by rw [Nat.zero_add];exact gate_slot v w
  have b : Guard p (0+v.length+1) w.length := by rw [Nat.zero_add];exact (target v w).guard
  have q := branch enable p n (source v w).guard t b f a
  have r := zero_input enable p n (source v w).guard t f
  have s := zero_output enable p n (source v w).guard t f
  have u : input (seed enable p) n=p := funext (measured _ _ _)
  have m : word p 0 v.length=value v := (source v w).value_eq
  have g : word p (v.length+1) w.length=value w := (target v w).value_eq
  dsimp only at q r s ⊢
  rw [Nat.zero_add,u,m,g] at q
  rw [Nat.zero_add,u,m] at r
  rw [Nat.zero_add] at s
  rw [u,m,g]
  exact ⟨rfl,rfl,r,s,q⟩

end Rule30.Twin.Dual.Borrow
