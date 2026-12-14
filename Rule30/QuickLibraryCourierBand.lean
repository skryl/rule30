import Rule30.QuickLibraryCourierMemory

/-!
Every sufficiently low ray participates, including the ones between
successive first differences. Move down 26 rays and forward 16 ticks.
The operation uses the same four offsets but addresses the opposite
record. Both commands are written on the same travelling signal.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def PairOps (x : Row) (r j : Int) (d : Distance) (q b : Bool) : Prop :=
  let y := moving x 16
  let p := script d q
  x (slot j q)=b ∧ y (slot (j-26) q)=(!b) ∧
  moving (Seal.edit x (slot j q)) 16 (slot (j-26) q)=b ∧
  Performs x r p b ∧ Performs y (r-26) p (!b) ∧
  ((!b) ^^ p.invert)=(!(b ^^ p.invert))

variable {x : Row} {r j : Int} {t : Nat} {q b i l : Bool} {d : Distance}

theorem WideDrive.pair (h : WideDrive x (r-26) t j q b) (e : r=j-↑d.val) :
    PairOps x r j d q b := by
  have le : r≤j := by omega
  have a := h.drive
  have alt := (a.compare (by omega)).other.go 2
  have m : edge j 2=j-26 := by unfold edge; omega
  have f : turn q 2=q ∧ carry q b 2=(!b) := two q b 0
  have g : carry q (!b) 2=b := by rw [opposite,f.2,Bool.not_not]
  rw [m,f.1,g] at alt
  obtain ⟨z,u,k⟩ := h
  have h₁ : WideDrive x r t j q b := ⟨z,u,fun v hv => k v (by omega)⟩
  have w := u.go 2
  rw [m,f.1,f.2] at w
  have h₂ : WideDrive (moving x 16) (r-26) (t+16) (j-26) q (!b) :=
    ⟨_,w,above k _⟩
  refine ⟨a.raw (by omega),h₂.drive.raw (by omega),alt.raw (by omega),h₁.perform e,
    h₂.perform (by omega),?_⟩
  cases b <;> cases (script d q).invert <;> rfl

theorem Program.pair (h : Program x j (r-26) i l b) (far : 108≤hops j r) :
    PairOps (moving x (contact j r)) r (point j r) (residue j r)
      (steering j r i l) (value j r i l b) := by
  have a : r≤j-65 := by unfold hops at far; omega
  exact (h.wide _ far).pair (split a)

def depth (j r : Int) := (j+35-r).toNat

theorem sweep (a : Seal.phase 0 j=64) (i l b : Bool) (r : Int) (far : r≤j-1469) (m : Nat) :
    let u := m*periodAt (depth j r)+contact j r
    PairOps (moving (seed j i l b) u) r (point j r) (residue j r)
      (steering j r i l) (value j r i l b) := by
  let x := seed j i l b
  have high (k : Nat) (v : Int) (hv : r-26<v) :
      moving x (k*periodAt (depth j r)) v=x v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm,Seal.hold (patch a i l b).high _ _ v (by unfold depth; omega)]
      exact ih
  have p : Program (moving x (m*periodAt (depth j r))) j (r-26) i l b :=
    ⟨a,by omega,high m⟩
  dsimp only
  rw [moving_add]
  exact p.pair (by unfold hops; omega)

end Rule30.Quick.Seven.Library.Courier
