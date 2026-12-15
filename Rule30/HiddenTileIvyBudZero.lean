import Rule30.HiddenTileIvyBudResult

/-! Exhaustion dates including the 00 input. No generated
symbols follow the zeros on this input. The ordinary reset
has exactly the same dormant value as the one-write cases. -/
namespace Rule30.HiddenTile.Ivy.Bud.Block
open Twig (Raw)

variable {a b : Bool} {x : Row} {n t u : Nat}

theorem emptyPair (n : Nat) (l : u≤4*n) :
    queue n false false (2+u)=zeros (4*n-u) := by
  rw [strip _ _ l,show waiting false false=[] by rfl,List.append_nil]

theorem Loaded.emptyPair (g : Loaded x n false false) (l : u≤4*n) :
    queue n false false (2+u)=zeros (4*n-u) ∧
    bit (run x) (4*n) 0 u=false ∧ Raw (aperture x (4*n) 0) false :=
  ⟨Block.emptyPair n l,g.bitAt _ l,g.writes.1⟩

theorem early (n : Nat) (a b : Bool) (e : t<4*n+2) : queue n a b t≠[] := by
  rcases t with _|(_|t)
  · change [a,b]++zeros (4*n)≠[]
    simp
  · unfold queue
    rw [Fifo.tick]
    change Fifo.takeOne [true] (a::b::zeros (4*n))≠[]
    cases a <;> simp [Fifo.takeOne]
  have z := during a b (show t<4*n by omega)
  intro q
  rw [show 2+t=t+1+1 by omega,q] at z
  contradiction

theorem zeroDate (n : Nat) (t : Nat) :
    queue n false false t=[] ↔ 4*n+2≤t := by
  constructor
  · intro q
    exact Nat.le_of_not_gt (fun h => early _ _ _ h q)
  intro e
  have h : queue n false false (4*n+2)=[] := by
    rw [Nat.add_comm,emptyPair _ (Nat.le_refl _),Nat.sub_self]
    rfl
  exact Fifo.line.done (p:=source) (w:=word n false false) h e

theorem oneDate (n : Nat) (a b : Bool) (h : a≠b) (t : Nat) :
    queue n a b t=[] ↔ 4*n+3≤t := by
  have e : (a || b)=true ∧ (a && b)=false := by
    cases a <;> cases b <;> first | contradiction | decide
  constructor
  · intro q
    by_cases z : t<4*n+2
    · exact False.elim (early _ _ _ z q)
    by_cases r : t=4*n+2
    · rw [r,pendingPair e.1,e.2] at q
      contradiction
    omega
  intro l
  have z := arrives n a b
  rw [e.2] at z
  exact Fifo.line.done (p:=source) (w:=word n a b) z l

end Rule30.HiddenTile.Ivy.Bud.Block
