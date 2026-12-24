import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinAddress

/-! A single pair addresses every loaded slot of the right parity.
The arrival times increase strictly. On the reversible branch a
single changed source cell complements the undisturbed reference
at each matching contact, with no per-target calibration. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

def broadcast (m : Nat) (w : Word) (o a b : Bool) :=
  send o a b (loaded m w)

def pulse (m : Nat) (w : Word) (o d : Bool) :=
  broadcast m w o false ((!o) ^^ d)

variable {n m : Nat} {o : Bool} (w : Word) (a b : Bool)

theorem intact (m : Nat) (o : Bool) (l : n<m) :
    broadcast m w o a b (slot n)=w n := by
  have f := far n
  have h := bounds o
  rw [broadcast,right (installed m w) _ _ _ _ (by omega),literal m w n l]

theorem parallel (l : n<m) (h : lane n=o) :
    broadcast m w o a b=config m w n a b (w n) := by
  have z : put (loaded m w) (slot n) (w n)=loaded m w := by
    funext i
    rw [put]
    split
    next e =>
      subst i
      exact (literal m w n l).symm
    rfl
  rw [broadcast,config,trial,z,h]

theorem preserved (l : n<m) (h : lane n=o) (t : Nat) (e : t≤time n) :
    ray (broadcast m w o a b) t (slot n)=ray (loaded m w) t (slot n) := by
  rw [parallel w a b l h,read w a b _ l _ e,phase,literal m w n l,Bool.xor_assoc]
  simp

theorem distribute (l : n<m) (h : lane n=o) :
    let x := broadcast m w o true b
    ray x (time n+1) (slot n)=
      ((!bias (loaded m w) (slot n) o (time n) true) ^^ ray x 3 58287) := by
  subst o
  dsimp only
  rw [parallel w true b l rfl]
  exact transfer w b (w n) l

theorem single (m : Nat) (o d : Bool) (i : Int) (l : i≠↑(upper o)-1) :
    pulse m w o d i=loaded m w i := by
  by_cases f : i=upper o
  · subst i
    rw [pulse,broadcast,(pins _ _ _ _).1,top (installed m w),Bool.false_xor]
  exact untouched (installed m w) _ _ _ _ f l

theorem wire (m : Nat) (o d : Bool) :
    pulse m w o d (↑(upper o)-1)=(loaded m w (↑(upper o)-1) ^^ d) := by
  have g := (pins o false (!o) (loaded m w)).2
  rw [idle (installed m w)] at g
  rw [pulse,broadcast,(pins _ _ _ _).2,g]
  cases o <;> cases d <;> decide

theorem invert (m n : Nat) (d : Bool) (h : lane n=o) :
    ray (pulse m w o d) (time n+1) (slot n)=(ray (loaded m w) (time n+1) (slot n) ^^ d) := by
  have e := timing n
  subst o
  unfold distance at e
  have g := carry (fun i r => single w m (lane n) d i (Ne.symm (Int.ne_of_lt r)))
    (wire w m (lane n) d) (time n+1)
  rwa [show (↑(upper (lane n)):Int)-1+2*↑(time n+1:Nat)=↑(slot n) by omega] at g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
