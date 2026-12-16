import Rule30.PentaPostSparse

/-! An explicit enumeration covering every eventually periodic
western preparation with blank east. -/
namespace Rule30.Penta.Post
namespace Sparse
set_option Elab.async false
open Plan.Packed (pack pack_bit)

def join : Nat → Nat → Nat
  | 0, b => 2*b+1
  | a+1, b => 2*join a b

def split (n : Nat) : Nat × Nat :=
  if n=0 then (0,0) else if n%2=1 then (0,n/2) else
  let p := split (n/2)
  (p.1+1,p.2)
termination_by n
decreasing_by omega

theorem join_pos (a b : Nat) : 0<join a b := by
  induction a with
  | zero => rw [join];omega
  | succ a h => rw [join];omega

theorem split_join (a b : Nat) : split (join a b)=(a,b) := by
  induction a with
  | zero => rw [join,split,if_neg (by omega),if_pos (by omega),show (2*b+1)/2=b by omega]
  | succ a ih =>
    have h := join_pos a b
    rw [join,split,if_neg (by omega),if_neg (by omega),
      show 2*join a b/2=join a b by omega,ih]

def fold (b p d : Nat) : Nat :=
  if d<b+(p+1) then d else fold b p (d-(p+1))
termination_by d
decreasing_by omega

def encode (b p : Nat) (x : Row) :=
  join b (join p (pack (fun i => x (-↑i)) (b+(p+1))))

def trial (z : Nat) : Row :=
  let a := split z
  let c := split a.2
  fun i => if 0<i then false else c.2.testBit (fold a.1 c.1 (-i).toNat)

variable {x : Row} {b p : Nat}

theorem folded (h : ∀d≥b,x (-↑(d+(p+1)))=x (-↑d)) (d : Nat) :
    fold b p d<b+(p+1) ∧ x (-↑(fold b p d))=x (-↑d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [fold]
    split
    · exact ⟨by omega,rfl⟩
    have g := ih (d-(p+1)) (by omega)
    have y := h (d-(p+1)) (by omega)
    rw [Nat.sub_add_cancel (by omega : p+1≤d)] at y
    exact ⟨g.1,g.2.trans y.symm⟩

theorem listed (a : Clear x) (h : Periodic x) : ∃z,trial z=x := by
  obtain ⟨b,q,pos,f⟩ := h
  cases q with
  | zero => omega
  | succ p =>
    refine ⟨encode b p x,?_⟩
    funext i
    simp only [trial,encode,split_join]
    by_cases e : 0<i
    · rw [if_pos e,a i e]
    obtain ⟨g,w⟩ := folded f (-i).toNat
    rw [if_neg e,pack_bit,decide_eq_true g,Bool.true_and,w,
      show -(↑(-i).toNat:Int)=i by omega]

theorem covers (a : Clear x) (f : Periodic x) (cut : Nat) :
    ∃n,cut≤n ∧ trial (split n).2=x := by
  obtain ⟨z,h⟩ := listed a f
  have w (i : Nat) : i<join i z := by
    induction i with
    | zero => exact join_pos _ _
    | succ i ih => rw [join];omega
  exact ⟨join cut z,Nat.le_of_lt (w cut),by rw [split_join];exact h⟩

end Sparse
end Rule30.Penta.Post
