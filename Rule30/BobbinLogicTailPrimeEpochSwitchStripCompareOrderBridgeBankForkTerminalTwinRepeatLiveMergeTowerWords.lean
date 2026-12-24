import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerBranch
import Rule30.CouplerStripeBankDegreeDial

/-! Any finite simultaneous assignment can be read on one
orbit, using a computable offset from any sufficiently late
starting time. The base period need not be four. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word Table)

def mark (x : Row) (p s : Nat) (w : Word) : Nat → Nat
  | 0 => s
  | n+1 =>
    let t := mark x p s w n
    if Carrier.sample x t (rank x p n)=w n then t else t+width p n

variable {x : Row} {p s n : Nat} {w z : Word}

theorem advance (x : Row) (p s : Nat) (w : Word) (n : Nat) :
    let t := mark x p s w n
    mark x p s w (n+1)=if get x p t n=w n then t else t+width p n := by
  rw [mark]
  simp only [Carrier.sample_eq,get]

theorem same (x : Row) (p s : Nat) (h : ∀i : Nat,i<n → w i=z i) :
    mark x p s w n=mark x p s z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mark,mark,h _ (by omega),ih (fun i l => h i (by omega))]

theorem later (x : Row) (p s : Nat) (w : Word) (n : Nat) : s≤mark x p s w n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [mark]
    split <;> omega

theorem bound (x : Row) (p s : Nat) (w : Word) (n : Nat) (v : 0<p) :
    mark x p s w n<s+width p n := by
  induction n with
  | zero => simp [mark,width,v]
  | succ n ih =>
    rw [mark,double]
    split <;> omega

theorem offset (x : Row) (p s : Nat) (w : Word) (n : Nat) :
    ∃k : Nat,mark x p s w n=s+p*k := by
  induction n with
  | zero => exact ⟨0,by simp [mark]⟩
  | succ n ih =>
    obtain ⟨k,e⟩ := ih
    rw [mark]
    split
    · exact ⟨k,e⟩
    exact ⟨k+2^n,by rw [e,Nat.mul_add,width,Nat.add_assoc]⟩

theorem assigned (h : Base x p) (g : age x p n≤s) (w : Word) :
    ∀i : Nat,i<n → get x p (mark x p s w n) i=w i := by
  induction n with
  | zero => exact fun i l => False.elim (Nat.not_lt_zero i l)
  | succ n ih =>
    have a := Nat.le_trans (mature h (Nat.le_succ n)) g
    have b := Nat.le_trans a (later x p s w n)
    intro i l
    rw [advance]
    by_cases z : i=n
    · subst i
      split
      · assumption
      rename_i r
      rw [doubled h n b]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ r
    have v : i<n := by omega
    split
    · exact ih a i v
    rw [earlier h v b]
    exact ih a i v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
