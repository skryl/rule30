import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinLatch

/-! At contact the adjacent two cells output the negated
command and negated old value. One tick later they combine
the old and new contents. A destructive write thus also
produces a physical XOR of its new and old operands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

variable {x y : Row} {j : Int} {o : Bool} {s t : Nat}

theorem keep (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (a b v : Bool) (u : Nat) (e : u<t) :
    ray (trial y j o a b v) u (j-1)=false := by
  unfold distance at l
  rw [trial,ahead (right (putReady h r v) o a b) u _ (by omega),
    (putLow y j v).after u _ (Int.le_refl _),g]

theorem latched (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (p : y (j+1)=true) (a b v : Bool) (u : Nat) (e : u≤t) :
    ray (trial y j o a b v) u (j+1)=true := by
  induction u with
  | zero =>
    have k : ray (trial y j o a b v) 0 (j+1)=trial y j o a b v (j+1) := by
      simp [ray,Rule30.run]
    have d := bounds o
    rw [k,fixed h r _ _ _ _ _ (by omega) (by omega) (by omega),p]
  | succ u ih =>
    rw [propagate (keep h r g l a b v u (by omega)),ih (by omega),Bool.or_true]

theorem adjacent (l : ray x t (j+1)=true) :
    ray x (t+1) (j+1)=(!ray x t (j-1)) ∧ ray x (t+1) (j+2)=(!ray x t j) := by
  rw [Carrier.advance,Carrier.advance,show j+1-2=j-1 by omega,show j+2-2=j by omega,
    show j+2-1=j+1 by omega,l]
  simp [localRule]

theorem response (l : ray x t (j+1)=true) :
    ray x (t+2) (j+2)=(ray x (t+1) j ^^ (!(ray x t (j-1) && ray x t j))) := by
  have b := adjacent l
  rw [show t+2=t+1+1 by omega,Carrier.advance,show j+2-2=j by omega,
    show j+2-1=j+1 by omega,b.1,b.2]
  exact (show ∀a b c : Bool,localRule a (!b) (!c)=(a ^^ (!(b && c))) by decide) _ _ _

variable {m n : Nat} (w : Word) (a b v : Bool)

theorem sense (l : n<m) :
    let x := config m w n a b v
    let j : Int := slot n
    ray x (time n+1) (j+1)=(!a) ∧ ray x (time n+1) (j+2)=(!ray x (time n) j) := by
  have h := installed m w
  have g := silent m w n l
  have z := latched h (distant n) g (timing n) (high m n w l) a b v _ (Nat.le_refl _)
  have r := adjacent z
  rw [(command h g (timing n) a b v).1] at r
  exact r

theorem readback (l : n<m) :
    let x := config m w n a b v
    let j : Int := slot n
    ray x (time n+2) (j+2)=(ray x (time n+1) j ^^ (!(a && ray x (time n) j))) := by
  have h := installed m w
  have g := silent m w n l
  have z := latched h (distant n) g (timing n) (high m n w l) a b v _ (Nat.le_refl _)
  have r := response z
  rw [(command h g (timing n) a b v).1] at r
  exact r

theorem mixed (l : n<m) :
    let x := config m w n true b v
    let j : Int := slot n
    ray x (time n+2) (j+2)=
      (bias (loaded m w) j (lane n) (time n) true ^^ ray x 3 58287 ^^ ray x (time n) j) := by
  dsimp only
  rw [readback w true b v l,transfer w b v l,Bool.true_and]
  exact (show ∀a b c : Bool,((!a) ^^ b ^^ (!c))=(a ^^ b ^^ c) by decide) _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
