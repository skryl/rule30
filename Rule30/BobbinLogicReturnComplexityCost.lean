import Rule30.BobbinLogicReturnComplexityGrammar

/-! Bounds for the substitutions, matrix, and quantifier eliminations.
The tables contain words already constructed by ordinary concatenation.
The six-entry starting basis is only an intermediate digit alphabet. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
open Branch (lever)
set_option Elab.async false

variable {n m i k p q B : Nat} {Γ : List Tape} {u v : Tape}

theorem mirror_size : ∀ d, (mirror d).length≤100 := by decide +kernel
theorem lever_size : ∀ d, (lever d).length≤100 := by decide +kernel
theorem packet_size : ∀ d, (Memory.packet true d).length≤100 := by decide +kernel

theorem Cheap.layers (a : Cheap n u) {f : Digit → Tape}
    (h : ∀ d, (f d).length≤100) (k : Nat) :
    Cheap (600*k+n) (Query.layers f k u) := by
  induction k with
  | zero => simpa [Query.layers] using a
  | succ k ih =>
    rw [Query.layers,show 600*(k+1)+n=600+(600*k+n) by omega]
    exact ih.subst h

theorem inject_cost (n i : Nat) (u : Tape) :
    Cheap (600*(n+i)+u.length) (inject n i u) :=
  (((spell u).layers lever_size i).layers mirror_size n).raise (by omega)

theorem literal_cost (n i j : Nat) : Cheap (600*(n+i)+1) (literal n i j) := by
  rw [literal]
  split
  · have g := ((inject_cost (n-1-j) i [3]).subst packet_size).layers mirror_size j
    exact g.raise (by simp only [List.length_cons,List.length_nil]; omega)
  exact (spell []).raise (Nat.zero_le _)

theorem starter_cost (n : Nat) (l : n≤B) : Cheap (n*(620*B)) (starter n) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact spell []
  | succ n ih =>
    rw [starter,Nat.succ_mul]
    have e : Cheap 17 enter := spell enter
    exact (e.pair ((ih (by omega)).subst mirror_size)).raise (by omega)

theorem z (f : digits ⊆ Γ) : []∈Γ := f (by decide)

theorem Cost.complement (a : Cost Γ p u) (f : digits ⊆ Γ) (l : n+i+1≤B) :
    Cost Γ (p+700*B) (Query.complement n i u) := by
  have g := (inject_cost n i [3]).move f
  exact ((a.inverse (z f) (6*n+i+1)).pair g).raise
    (by simp only [List.length_cons,List.length_nil]; omega)

theorem Cost.both (a : Cost Γ p u) (b : Cost Γ q v) (f : digits ⊆ Γ) (l : n+i+1≤B) :
    Cost Γ (p+q+900*B) (Query.both n i u v) := by
  have g := (inject_cost n i (lever 1)).move f
  exact (a.comm (b.comm g (z f) (6*n+i+2)) (z f) (6*n+i+2)).raise
    (by rw [show (lever 1).length=6 by rfl]; omega)

theorem Cost.combine (a : Cost Γ p u) (b : Cost Γ q v) (f : digits ⊆ Γ)
    (l : n+i+2≤B) (all : Bool) :
    Cost Γ (p+q+3000*B) (Query.combine n i all u v) := by
  have r : n+i+1≤B := by omega
  cases all
  · exact (((a.complement f r).both (b.complement f r) f r).complement
      (i:=i+1) (n:=n) (B:=B) f (by omega)).raise (by omega)
  exact (a.both b f r).raise (by omega)

theorem Cheap.bind (a : Cheap p u) (l : k+m+1+i+2≤B) (all : Bool) :
    Cheap (p+4500*B) (Query.bind k m i all u) := by
  refine a.share fun Γ f h => ?_
  have g := (show Cheap 2 [3,1] from spell [3,1]).layers mirror_size k
  have r := g.move f
  let n := k+m+1
  have other : Cost Γ (600*k+2+0+1+(600*k+2+10*(6*n+i+1))+1)
      (Query.other n k i u) := (r.pair (stored h)).pair (r.inverse (z f) _)
  exact ((stored h).combine other f l all).raise (by unfold n; omega)

/-- Syntax tree size, counting an occurrence of any variable as one node. -/
def size : Matrix → Nat
  | .var _ | .truth => 1
  | .neg a => size a+1
  | .meet a b => size a+size b+1

theorem matrix_cost (e : Matrix) (l : n+i+1≤B) :
    Cheap (size e*(1000*B)) (e.code n i) := by
  induction e generalizing i with
  | var j =>
    rw [size,Nat.one_mul]
    exact (literal_cost n i j).raise (by omega)
  | truth =>
    rw [size,Nat.one_mul]
    exact (inject_cost n i [3]).raise
      (by simp only [List.length_cons,List.length_nil];omega)
  | neg a ih =>
    rw [size,Nat.succ_mul]
    exact ((ih l).complement (List.Subset.refl _) l).raise (by omega)
  | meet a b ia ib =>
    rw [size,Nat.succ_mul,Nat.add_mul]
    have g : n+(i-1)+1≤B := by omega
    exact ((ia g).both (ib g) (List.Subset.refl _) g).raise (by omega)

theorem close_cost (qs : List Bool) (a : Cheap p u) (l : k+qs.length+i+qs.length+1≤B) :
    Cheap (p+qs.length*(4500*B)) (close k i u qs) := by
  induction qs generalizing k i p u with
  | nil => simpa [close] using a
  | cons x xs ih =>
    rw [List.length_cons] at l
    rw [close,List.length_cons,Nat.succ_mul]
    have g := a.bind (k:=k) (m:=xs.length) (i:=i) (B:=B) (by omega) x
    exact (ih (k:=k+1) (i:=i+1) g (by omega)).raise (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
