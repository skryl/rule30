import Rule30.PentaTollSwiftDigits

/-! Each frame stores its starting token. The tap in each digit
specifies the next token. When the frame ends, replay its tap
sequence on the stored token. Thus a decoder at the far end can
forget all the earlier digits. -/
namespace Rule30.Penta.Toll.Swift.Nine
set_option Elab.async false

structure Code (α : Type) where
  depth : Nat
  positive : 0<depth
  encode : α → List Bool
  decode : List Bool → α
  width : ∀a,(encode a).length=depth
  inverse : ∀a,decode (encode a)=a
  edge : α → Nat → α

namespace Code
variable {α : Type} (c : Code α)

def climb (d j : Nat) (a : α) : α :=
  match d with
  | 0 => a
  | t+1 => c.edge (climb t (j/9) a) (j%9/3)

def header (j : Nat) :=
  if (j/9)%3=2 then c.decode (bits c.depth (j/81))
  else c.climb (c.depth+1) j (c.decode (bits c.depth (j/9)))

def age (j : Nat) := distance (c.depth+1) j
def start (j : Nat) := c.header (j/9^(c.age j))
def label (j : Nat) := c.climb (c.age j) j (c.start j)

def side (j : Nat) := ((c.encode (c.start j))[c.age j]?.map Bool.toNat).getD 2
def child (j i : Nat) := 9*j+3*i+c.side j

def Valid (j : Nat) :=
  c.age j≤c.depth ∧ bits (c.age j) j=(c.encode (c.start j)).take (c.age j)

def root (a : α) := 81*pack (c.encode a).reverse+20

theorem sideBound (j : Nat) : c.side j<3 := by
  unfold side
  cases (c.encode (c.start j))[c.age j]? with
  | none => decide
  | some b => cases b <;> decide

theorem endAge {j : Nat} (e : j%3=2) : c.age j=0 := by
  rw [age,distance,if_pos e]

theorem endValid {j : Nat} (e : j%3=2) : c.Valid j := by
  rw [Valid,c.endAge e]
  exact ⟨Nat.zero_le _,rfl⟩

theorem endLabel {j : Nat} (e : j%3=2) : c.label j=c.header j := by
  rw [label,start,c.endAge e,Nat.pow_zero,Nat.div_one];rfl

theorem beginAt (a : α) : c.Valid (c.root a) ∧ c.label (c.root a)=a := by
  have h : (c.root a)%3=2 := by unfold root;omega
  refine ⟨c.endValid h,?_⟩
  rw [c.endLabel h,header,if_pos (by unfold root;omega),
    show c.root a/81=pack (c.encode a).reverse by unfold root;omega]
  have b := roundTrip (c.encode a).reverse
  rw [List.length_reverse,c.width,List.reverse_reverse] at b
  rw [b,c.inverse]

theorem nextDigit {j i : Nat} (hi : i<3) :
    (c.child j i)/9=j ∧ (c.child j i)%9/3=i ∧ (c.child j i)%3=c.side j := by
  have := c.sideBound j
  unfold child
  omega

variable {c} {j i : Nat}

theorem Valid.more (h : c.Valid j) (hi : i<3) (l : c.age j<c.depth) :
    c.Valid (c.child j i) ∧ c.label (c.child j i)=c.edge (c.label j) i := by
  have b : c.age j < (c.encode (c.start j)).length := by rwa [c.width]
  have sideBit : c.side j=((c.encode (c.start j))[c.age j]).toNat := by
    rw [side,List.getElem?_eq_getElem b];rfl
  obtain ⟨a,d,f⟩ := c.nextDigit (j:=j) hi
  rw [sideBit] at f
  have small : (c.child j i)%3≠2 := by rw [f];cases (c.encode (c.start j))[c.age j] <;> decide
  have reached : c.age (c.child j i)=c.age j+1 := by
    rw [age,distance,if_neg small,a,shorter (d:=c.depth) (j:=j) (by exact Nat.le_of_lt l)]
    rfl
  have same : c.start (c.child j i)=c.start j := by
    rw [start,reached,Nat.pow_succ,Nat.mul_comm (9^_),←Nat.div_div_eq_div_mul,a];rfl
  constructor
  · refine ⟨by omega,?_⟩
    rw [reached,same,bits,a,h.2,List.take_succ_eq_append_getElem b,f]
    cases (c.encode (c.start j))[c.age j] <;> rfl
  rw [label,reached,same,climb,a,d];rfl

theorem Valid.finish (h : c.Valid j) (hi : i<3) (l : c.age j=c.depth) :
    c.Valid (c.child j i) ∧ c.label (c.child j i)=c.edge (c.label j) i := by
  obtain ⟨a,d,f⟩ := c.nextDigit (j:=j) hi
  rw [side,List.getElem?_eq_none (by rw [l,c.width];exact Nat.le_refl _)] at f
  change (c.child j i)%3=2 at f
  have r := h.2
  rw [l,List.take_of_length_le (Nat.le_of_eq (c.width _))] at r
  have n : j%3≠2 := by
    intro e
    have := c.endAge e
    have := c.positive
    omega
  refine ⟨c.endValid f,?_⟩
  rw [c.endLabel f,header,a,if_neg n,r,c.inverse,climb,a,d,label,l]

theorem Valid.next (h : c.Valid j) (hi : i<3) :
    c.Valid (c.child j i) ∧ c.label (c.child j i)=c.edge (c.label j) i :=
  (Nat.lt_or_eq_of_le h.1).elim (h.more hi) (h.finish hi)

end Code
end Rule30.Penta.Toll.Swift.Nine
