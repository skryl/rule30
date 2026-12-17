import Rule30.BobbinReachPin

/-! The silent input of a loaded panel tolerates arbitrary eastern changes at every subsequent tick. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

def Shield (x : Row) (d : Int) :=
  (∃ t, Locked x d t) ∨
  ∃ t g gs,Lower x d t ∧ Stage.holds g x d ∧ g.width≤31 ∧ Coupler.silence t g gs=true

theorem Shield.high (h : Coupler.Panel x d) (e : x (d+31)=true) : Shield x d :=
  Or.inr ⟨4,Coupler.upperBit,Coupler.upperBitPath,h.1,⟨44,by decide,h.input e⟩,
    Nat.le_refl _,Coupler.lockPath⟩

theorem Shield.stays (h : Shield x d) : Shield (step x) d := by
  rcases h with ⟨t,p⟩|⟨t,g,gs,l,p,b,q⟩
  · exact Or.inl ⟨_,p.step.2⟩
  cases gs with
  | nil =>
    have z : Locked x d t := (Coupler.closed l p q).2
    exact Or.inl ⟨_,z.step.2⟩
  | cons a gs =>
    rw [Coupler.silence,Bool.and_eq_true] at q
    obtain ⟨_,u,f⟩ := Stage.advance l p q.1
    have c := q.1
    rw [Stage.valid,Bool.and_eq_true,decide_eq_true_eq] at c
    exact Or.inr ⟨_,a,gs,u,f,Nat.le_trans c.1 b,q.2⟩

theorem Shield.arbitrary (h : Shield x d) (e : ∀ j≤d+31,y j=x j) : Shield y d := by
  rcases h with ⟨t,p⟩|⟨t,g,gs,l,⟨a,k,p⟩,b,q⟩
  · exact Or.inl ⟨_,closed p (fun j r => e j (by omega))⟩
  exact Or.inr ⟨t,g,gs,fun i => (e _ (by omega)).trans (l i),
    ⟨a,k,fun i r => (p i r).trans (e _ (by omega)).symm⟩,b,q⟩

theorem Shield.forever (h : Shield x d) : Off x d := by
  rcases h with ⟨t,p⟩|⟨t,g,gs,l,p,b,q⟩
  · exact p.forever
  exact (Coupler.closed l p q).1

theorem Shield.edit (h : Shield x d) (z : Nat → Row)
    (u : ∀ j≤d+31,z 0 j=x j) (v : ∀ n,∀ j≤d+31,z (n+1) j=step (z n) j)
    (a m : Nat) : ¬hit (z m) (d-41*↑a) := by
  have f : Shield (z m) d := by
    induction m with
    | zero => exact h.arbitrary u
    | succ m ih => exact ih.stays.arbitrary (v m)
  exact f.forever a 0

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
