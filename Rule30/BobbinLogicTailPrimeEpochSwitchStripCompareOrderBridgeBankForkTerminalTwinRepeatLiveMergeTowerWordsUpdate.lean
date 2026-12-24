import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsFold

/-! The table gives the actual update at every aligned sample.
It depends only on the current lower registers, independently
of the old receiver and of all higher assigned values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

variable {x : Row} {p s n t : Nat} {w z : Word}

theorem lower (x : Row) (p s d : Nat) (v : ∀i : Nat,i<n → w i=z i) :
    action x p s n d w=action x p s n d z := by
  simp only [action,same x p s v]

theorem difference (h : Base x p) (a : age x p n≤s) (b : age x p n≤t)
    (g : Agree (↑(rank x p n)-1) (ray x s) (ray x t)) (d : Nat) :
    (get x p s n ^^ get x p (s+d) n)=(get x p t n ^^ get x p (t+d) n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have f := g.after d (↑(rank x p n)-2) (by omega)
    rw [←Carrier.add,←Carrier.add] at f
    rw [←Nat.add_assoc,←Nat.add_assoc,physical h n (by omega),physical h n (by omega),f]
    exact (show ∀a b c d u : Bool,(a ^^ b)=(c ^^ d) →
      (a ^^ (u ^^ b))=(c ^^ (u ^^ d)) by decide) _ _ _ _ _ ih

theorem actual (h : Base x p) (g : age x p n≤s) (d k : Nat) (w : Word)
    (v : ∀i : Nat,i<n → get x p (s+p*k) i=w i) :
    (get x p (s+p*k) n ^^ get x p (s+p*k+d) n)=action x p s n d w := by
  obtain ⟨j,e⟩ := offset x p s w n
  have m := assigned h g w
  rw [e] at m
  have f := period h g (i:=k) (j:=j) (fun i l => (v i l).trans (m i l).symm)
  simp only [action,e]
  exact difference h (by omega) (by omega) f d

theorem update (h : Base x p) (g : age x p n≤s) (d k : Nat) :
    get x p (s+p*k+d) n=(get x p (s+p*k) n ^^ action x p s n d (get x p (s+p*k))) := by
  rw [←actual h g d k _ (fun _ _ => rfl)]
  exact (show ∀u v : Bool,v=(u ^^ (u ^^ v)) by decide) _ _

theorem control (h : Base x p) (g : age x p n≤s) (k : Nat) (w : Word)
    (v : ∀i : Nat,i<n → get x p (s+p*k) i=w i) :
    ray x (s+p*k) (↑(rank x p n)-2)=action x p s n 1 w := by
  rw [←actual h g 1 k w v,physical h n (by omega)]
  exact (show ∀u v : Bool,u=(v ^^ (u ^^ v)) by decide) _ _

theorem uniform (h : Base x p) (g : age x p n≤s) (d k : Nat) :
    action x p (s+p*k) n d=action x p s n d := by
  funext w
  have b := assigned h (Nat.le_trans g (Nat.le_add_right s (p*k))) w
  obtain ⟨j,e⟩ := offset x p (s+p*k) w n
  rw [Nat.add_assoc,←Nat.mul_add] at e
  rw [e] at b
  simp only [action,e]
  exact actual h g d _ w b

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
