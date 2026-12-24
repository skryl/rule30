import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWrite

/-! Consecutive links share an actual register at an actual
tick. Every finite length works, with the launch chosen late
enough to have settled all the ranks it uses. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray)

def moment (p s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => moment p s n+width p n

def message (x : Row) (p s i : Nat) := get x p (moment p s i) i

def Chain (x : Row) (p s n : Nat) :=
  ∀i : Nat,i<n →
    let t := moment p s i
    message x p s (i+1)=(command x p t i ^^ get x p t (i+1)) ∧
    ∃k u : Nat,(k=1 ∨ k=3) ∧ Write x p i t (atBlock p t i k) u

theorem elapsed (p s n : Nat) : moment p s n+p=s+width p n := by
  induction n with
  | zero => simp [moment,width]
  | succ n ih => rw [moment,double];omega

theorem ordered {x : Row} {p : Nat} (h : Base x p) (s n : Nat) :
    s≤moment p s n ∧ moment p s n<moment p s (n+1) := by
  have b := Nat.mul_pos h.pos (Nat.two_pow_pos n)
  have f : p≤width p n := by
    simpa [width] using Nat.mul_le_mul_left p (Nat.two_pow_pos n)
  have e := elapsed p s n
  rw [moment]
  unfold width at *
  omega

theorem chain {x : Row} {p s n : Nat} (h : Base x p) (g : age x p n≤s) :
    Chain x p s n := by
  intro i l
  have a := Nat.le_trans (mature h l) (Nat.le_trans g (ordered h s i).1)
  dsimp only [message,moment]
  exact ⟨write x p (moment p s i) i,transfer h a⟩

theorem firstRound {x : Row} {p : Nat} (h : Base x p) (r : Nat) :
    message x p (p*(2*r)) 0=get x p 0 0 := by
  have g := h.full.times r 0 (Int.le_refl _)
  rw [Nat.zero_add,←Nat.mul_two,Nat.mul_assoc] at g
  rw [message,moment,get,get,rank]
  exact g

theorem large (p n t : Nat) (v : 0<p) : ∃r : Nat,t<p*(2*r) ∧ n≤p*(2*r) := by
  have w := Nat.mul_le_mul_right (2*(n+t+1)) v
  exact ⟨n+t+1,by omega,by omega⟩

variable (a b c d : Bool) (e : Row)

theorem starts (n r : Nat) (l : age (outlet a b c d e) half n≤half*(2*r)) :
    let x := four a b c d e
    let y := outlet a b c d e
    message y half (half*(2*r)) 0=ray x 2544 58287 ∧ Chain y half (half*(2*r)) n := by
  have h := base a b c d e
  exact ⟨(firstRound h r).trans (initialBit a b c d e),chain h l⟩

theorem arbitrarilyLate (n t : Nat) :
    let x := four a b c d e
    let y := outlet a b c d e
    ∃r : Nat,t<half*(2*r) ∧ message y half (half*(2*r)) 0=ray x 2544 58287 ∧
      Chain y half (half*(2*r)) n := by
  obtain ⟨r,v,w⟩ := large half (age (outlet a b c d e) half n) t (base a b c d e).pos
  exact ⟨r,v,starts a b c d e n r w⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
