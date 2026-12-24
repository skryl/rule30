import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteOrder
import Rule30.Cascade

/-!
Once the write is selected, repeat it on a comoving prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A period for a whole moving prefix and every later observation in it. -/
def Period (x : Row) (L p : Nat) :=
  ∀r t q,q≤L → layer x (t+p*r) q=layer x t q

theorem periodic (x : Row) (off : Nat)
    (h : ∀z : Int,(off : Int)<z → x z=false)
    (L n : Nat) (u : off+908+L<n) : Period x L (2^n) := by
  intro r t q l
  have once (s : Nat) : layer x (s+2^n) q=layer x s q := by
    have v := Cascade.prefix_period x off h n s (↑off+908+↑q) (by omega)
    unfold Cascade.frame at v
    unfold layer site
    rw [show ↑(s+2^n : Nat)-908-(q : Int)=
          ↑off+↑(s+2^n : Nat)-(↑off+908+(q : Int)) by omega,
        show (s : Int)-908-↑q=↑off+↑s-(↑off+908+(q : Int)) by omega]
    exact v
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,once,ih]

variable {x y : Row} {a b L p q j : Nat}

theorem copy (h : Period x L p) (k : Period y L p) (r : Nat)
    (v : Diverge x y a b q j) (l : q≤L) (t : j≤L) :
    Diverge x y (a+p*r) (b+p*r) q j := by
  unfold Diverge
  rw [show a+p*r+1=a+1+p*r by omega,show b+p*r+1=b+1+p*r by omega,
    h _ _ _ l,k _ _ _ l,h _ _ _ t,k _ _ _ t,h _ (a+1) _ t,k _ (b+1) _ t]
  exact v

theorem copyDouble (h : Period x L p) (k : Period y L p) (r : Nat)
    (v : DoubleDrive x y a b) (l : 123≤L) :
    DoubleDrive x y (a+p*r) (b+p*r) := by
  refine ⟨copy h k r v.1 (by omega) l,?_⟩
  rw [h _ _ 121 (by omega),k _ _ 121 (by omega),h _ _ 122 (by omega),k _ _ 122 (by omega)]
  exact v.2

theorem copyChoice (h : Period x L p) (k : Period y L p) (r : Nat)
    (v : Choice x y a b q) (l : q+2≤L) :
    Choice x y (a+p*r) (b+p*r) q := by
  rcases v with v|v
  · refine Or.inl ⟨copy h k r v.1 (by omega) (by omega),?_⟩
    rw [h _ _ (q-1) (by omega),k _ _ (q-1) (by omega)]
    exact v.2
  refine Or.inr ⟨copy h k r v.1 (by omega) l,?_⟩
  rw [h _ _ (q+1) (by omega),k _ _ (q+1) (by omega)]
  exact v.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
