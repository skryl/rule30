import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSelect

/-! At each higher rank a nonlinear selection in A and B decides
whether the newest computed Toffoli result affects the operation.
The same eight rows, without any new phases, realize the entire
sequence. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave

def recent (n t : Nat) := (beginAt n t-220502)/16

theorem update (n t : Nat) (l : ready (n+1)≤t) (a b z : Bool) :
    current n (t+1) a b z=(current n t a b z ^^ control n t a b z) :=
  (active n t l a b z).write

structure Use (n t : Nat) (a b enabled : Bool) : Prop where
  maskEq : mask n t a b false=mask n t a b true ↔ enabled=true
  input : ∃m : Bool,∀z : Bool,sent n t a b z=(answer a b z (recent n t) ^^ m)
  sensitive : control n t a b false≠control n t a b true ↔ enabled=true
  command : ∃v : Bool,∀z : Bool,
    control n t a b z=(v ^^ (enabled && answer a b z (recent n t)))
  flight : ∀z : Bool,transfer n t a b z
  first : ∀z : Bool,current n (t+1) a b z=(current n t a b z ^^ control n t a b z)
  more : ∀z : Bool,∀k : Nat,
    control n (t+width (n+1)*k) a b z=control n t a b z

structure Relay (n t : Nat) : Prop where
  prior : Packed.arrival (recent n t)+1≤beginAt n t
  delay : beginAt n t<Packed.arrival (recent n t)+1+16
  near : waitAt n t≤3
  acquired : rises n t
  gate : ∃f g w : Bool,∀a b : Bool,Use n t a b (Trio.test f g w a b)
  directLine : ∃d : Nat,d<2127 ∧ ∀a b z : Bool,∀k : Nat,
    direct n (t+width (n+1)*k) d a b z (control n t a b z)

theorem actual (n t : Nat) (l : fromTime n 0≤t) (o : rises n t) :
    Relay n t := by
  have p : ready (n+1)≤t := Nat.le_trans (Nat.le_max_left _ _) l
  have u : settled≤beginAt n t := by unfold fromTime at l;unfold beginAt;omega
  have y : 220502≤beginAt n t :=
    Nat.le_trans (by decide : 220502≤settled) u
  refine ⟨by unfold Packed.arrival recent;omega,by unfold Packed.arrival recent;omega,
    nearby _ _,o,?_,route _ _ l⟩
  obtain ⟨f,g,w,h⟩ := alternative _ (nonlinear p o)
  refine ⟨f,g,w,?_⟩
  intro a b
  rw [←h]
  refine ⟨sameMask n t l a b,through _ _ u _ _ _,?_,controls _ _ _ _ _,
    flight n t l a b,update n t p a b,controlAgain n t p a b⟩
  exact (show ∀x y : Bool,x≠y ↔ (x ^^ y)=true by decide) _ _

theorem series (n : Nat) : Relay n (date n) :=
  actual _ _ (order n).1 (order n).2.2.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
