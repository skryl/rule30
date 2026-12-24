import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveFront

/-! The same incoming pulse does two different things to the
previously selected bit. The short bit is phase-complemented.
The long bit is overwritten independently of its old value. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray)

variable {x y : Row}

theorem shortPhase (s : staged x false) (h : present x true) :
    ray x (14797+1) 87867=(!value false (x 87867) (14797+1)) := by
  have m : ray x 14797 87865=(!ray (tape (ref false)) 14797 87865) :=
    front s h 14797 (by decide)
  have g : ray x 14797 87866=ray (tape (ref false)) 14797 87866 :=
    outside s h _ _ (by decide) (by decide)
  have v : ray x 14797 87867=value false (x 87867) 14797 :=
    beforeArrival s h _ (by decide)
  have a : ray (tape (ref false)) 14797 87866=false := guard false 14797
  unfold value phase at v ⊢
  rw [show dest false=87867 by decide,show ((↑(87867:Nat)):Int)=87867 by decide] at v ⊢
  rw [Carrier.advance x 14797,Carrier.advance (tape (ref false)) 14797,
    show (87867:Int)-2=87865 by decide,
    show (87867:Int)-1=87866 by decide,m,g,a,v]
  exact (show ∀a b c : Bool,localRule (!a) false (b ^^ c)=(!(localRule a false b ^^ c))
    by decide) _ _ _

theorem offset (q : Bool) (k t : Nat) : phase q (t+32*k)=phase q t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show t+32*(k+1)=t+32*k+16+16 by omega,complement,complement,Bool.not_not,ih]

theorem short (s : staged x false) (h : present x true) :
    ray x 14798 87867=(!x 87867) := by
  have a : phase false 14=phase false 0 := by
    rw [phase,phase,atRay,atRay]
    decide +kernel
  have b : phase false (14797+1)=phase false 0 := (offset false 462 14).trans a
  have v := shortPhase s h
  rw [value,b] at v
  exact v.trans ((show ∀u v : Bool,(!(u ^^ (u ^^ v)))=(!v) by decide) _ _)

theorem arrival (s : staged x true) (h : present x true) :
    ray x 85533 229337=true := by
  have m : ray x 85533 229337=(!ray (tape (ref true)) 85533 229337) :=
    front s h 85533 (by decide)
  have g : ray (tape (ref true)) 85533 229337=false := guard true 85533
  rw [m,g]
  rfl

theorem long (s : staged x true) (h : present x true) :
    ray x 85534 229338=(!ray x 85533 229336) := by
  rw [show 85534=85533+1 by decide,Carrier.advance,
    show (229338:Int)-2=229336 by decide,show (229338:Int)-1=229337 by decide,arrival s h]
  exact (show ∀u v : Bool,localRule u true v=(!u) by decide) _ _

theorem erased (s : staged x true) (h : present x true) (g : staged y true)
    (v : present y true) : ray x 85534 229338=ray y 85534 229338 := by
  have a : zone x y (↑(dest true)-1) := fun i l p => (s i l p).trans (g i l p).symm
  have b := step (t:=85533) a (fun u l =>
    (h u (by rw [duration];omega)).trans (v u (by rw [duration];omega)).symm)
  rw [long s h,long g v,b _ (by decide) (by decide)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
