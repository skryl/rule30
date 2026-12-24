import Rule30.CouplerStripeQuartetRank

/-! A clock tap with the usual power-of-two half-period yields
an indefinitely recurring controller without preparing its eastern
continuation. The period of the command stream is exact. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

structure Engine (x : Row) (s : Nat) (k : Int) (P : Nat) : Prop where
  source : Source x s k P
  residue : P%6=2 ∨ P%6=4
  all : Writes x k P s
  repeats : ∀t,s+8*(2*P+20)≤t → word x k (t+2*P)=word x k t
  least : ∀d a,(∀u,a≤u → word x k (u+d)=word x k u) → 2*P ∣ d

variable {x : Row} {s t P R : Nat} {k l : Int}

theorem Source.engine (h : Source x s k P) (n : Nat) (r : P=2*2^n) :
    Engine x s k P := by
  have z : P%6=2 ∨ P%6=4 := r.symm ▸ power n
  exact ⟨h,z,h.complete z,fun _ => h.period z,
    h.least (n+1) (by rw [Nat.pow_succ,Nat.mul_comm,r])⟩

theorem Engine.separate (h : Engine x s k P) (a : Engine x t l R)
    (e : k<l) : k+10≤l := h.source.spacing h.residue a.source e

theorem Engine.sensitive (h : Engine x s k P) (u : Nat) (a : s≤u) :
    ∃j,j<7 ∧ word x k (u+j)≠word x k (u+P+j) := by
  apply Classical.byContradiction
  intro e
  have g : ray x u k=ray x (u+P) k :=
    recover (fun i l => Classical.byContradiction fun d => e ⟨i,l,d⟩)
  rw [h.source.flips _ a] at g
  exact (show ∀a : Bool,a≠(!a) by decide) _ g

theorem Engine.controls (h : Engine x s k P) (u : Nat) (a : s≤u) (b : Bool) :
    ∃t,u<t ∧ t≤u+2*P+18 ∧ Branch x k t b := h.all.branches u a b

theorem ofTap {j : Nat} (h : Clock.Tap x P j)
    (n : Nat) (r : P=2*2^n) : Engine x ((j-1)*P+P+1) j P := by
  exact (start (fun _ u => h.guard u) h.flip).engine n r

theorem infinite {x : Row} (h : Clock.Root x) (n : Nat) :
    ∃j,Clock.Tap x (2*2^n) j ∧ Engine x ((j-1)*(2*2^n)+2*2^n+1) j (2*2^n) := by
  obtain ⟨j,g⟩ := h.clocks (Nat.mul_pos (by decide : 0<2) (Nat.two_pow_pos n))
  exact ⟨j,g,ofTap g n rfl⟩

end Rule30.WriteChain.Quartet
