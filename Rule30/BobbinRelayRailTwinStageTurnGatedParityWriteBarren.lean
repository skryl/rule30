import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteLocal

/-!
A constant ray forces an expanding zero region directly below it. A known adjacent pair bounds the time to the next low.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {t q n : Nat} {b : Bool}

theorem predecessors (l : 2≤q)
    (h : layer x (t+1) q=layer x t q) :
    layer x t (q-1)=false ∧ layer x t (q-2)=false := by
  have a := update x t (q-2)
  rw [Nat.sub_add_cancel l,show q-2+1=q-1 by omega,h] at a
  cases u : layer x t q <;> cases v : layer x t (q-1) <;> cases w : layer x t (q-2) <;>
    simp [u,v,w] at a ⊢

theorem empty (h : ∀r≤n,layer x (t+r) q=b) :
    ∀i,2≤i → i<q → q≤i+2*n → layer x t i=false := by
  induction n generalizing q b with
  | zero => intro i a v w;omega
  | succ n ih =>
    intro i a v w
    have s (r : Nat) (d : r≤n) :=
      predecessors (by omega : 2≤q) (x:=x) (t:=t+r)
        (by rw [Nat.add_assoc,h _ (by omega),h _ (by omega)])
    have r := s 0 (by omega)
    rw [Nat.add_zero] at r
    rcases (show i=q-1 ∨ i=q-2 ∨ i<q-2 by omega) with l|l|l
    · rw [l];exact r.1
    · rw [l];exact r.2
    exact ih (fun j e => (s j e).2) i a l (by omega)

/-- Enough time for the nonzero lower pair to force a low on the other
control, with an explicit margin for the five-tick local argument. -/
def length (q : Nat) := 2+(q-117)/2

theorem opening (g : 123≤q) (h : layer x t 116≠layer x t 117) :
    ∃i≤length q,layer x (t+i) (q-1)=false := by
  apply Classical.byContradiction
  intro e
  have w (i : Nat) (l : i≤length q) : layer x (t+i) (q-1)=true := by
    cases v : layer x (t+i) (q-1) with
    | true => rfl
    | false => exact False.elim (e ⟨i,l,v⟩)
  have u := empty w 116 (by decide) (by omega) (by unfold length;omega)
  have v := empty w 117 (by decide) (by omega) (by unfold length;omega)
  exact h (u.trans v.symm)

theorem safe (q : Nat) (l : 123≤q) : 2*(38+(length q+4))≤q-1 := by
  unfold length
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
