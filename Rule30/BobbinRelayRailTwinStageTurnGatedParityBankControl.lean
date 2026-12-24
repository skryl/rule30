import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankBlock

/-!
A complement at the end of an even-length block forces an opening for a real controlled write during that block.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Swing (x : Row) (t q : Nat) :=
  layer x t (q-1)=false ∧
  layer x (t+1) (q+1)=(layer x t (q+1) ^^ layer x t q)

/-- At two corresponding times in consecutive blocks, one command toggles a
target and the other leaves it alone. -/
def Write (x : Row) (a b q : Nat) :=
  Swing x a q ∧ Swing x b q ∧ layer x a q≠layer x b q ∧
  (layer x (a+1) (q+1)=layer x a (q+1) ↔ layer x (b+1) (q+1)≠layer x b (q+1))

variable {x : Row} {t s q a b : Nat}

theorem held (h : 2≤q) (w : ∀i<2*s,layer x (t+i) (q-1)=true) :
    layer x (t+2*s) q=layer x t q := by
  induction s with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ s ih =>
    have r (i : Nat) (l : i<2*(s+1)) :
        layer x (t+i+1) q=(!layer x (t+i) q) := by
      have p := update x (t+i) (q-2)
      rw [Nat.sub_add_cancel h,show q-2+1=q-1 by omega,w i l] at p
      simp only [Bool.true_or,Bool.xor_true] at p
      exact p
    rw [show t+2*(s+1)=t+2*s+1+1 by omega]
    rw [show t+2*s+1=t+(2*s+1) by omega,r _ (by omega),←Nat.add_assoc,
      r _ (by omega),Bool.not_not]
    exact ih (fun i l => w i (by omega))

theorem free (h : 2≤q) (d : layer x (t+2*s) q≠layer x t q) :
    ∃i<2*s,layer x (t+i) (q-1)=false := by
  apply Classical.byContradiction
  intro f
  apply d
  apply held h
  intro i l
  cases v : layer x (t+i) (q-1) with
  | false => exact False.elim (f ⟨i,l,v⟩)
  | true => rfl

theorem swing (h : 2≤q) (v : layer x t (q-1)=false) : Swing x t q := by
  have p := update x t (q-1)
  rw [show q-1+2=q+1 by omega,show q-1+1=q by omega,v,Bool.or_false] at p
  exact ⟨v,p⟩

theorem write (h : 2≤q) (v : layer x a (q-1)=false)
    (w : Split (layer x b) (layer x a) q) : Write x a b q := by
  have g := swing h v
  have k := swing h ((w.same _ (by omega : q-1<q)).trans v)
  refine ⟨g,k,Ne.symm w.head,?_⟩
  rw [g.2,k.2]
  have u := w.head
  cases p : layer x a q <;> cases r : layer x b q <;>
    cases layer x a (q+1) <;> cases layer x b (q+1) <;> simp [p,r] at u ⊢

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
