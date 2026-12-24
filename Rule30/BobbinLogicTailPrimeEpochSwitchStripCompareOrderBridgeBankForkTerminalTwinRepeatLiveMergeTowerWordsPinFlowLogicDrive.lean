import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicThirteen
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminal

/-! Agreement through ray 29 at the first read suffices
to determine every later visit to the thirteen receivers
after a bounded delay. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)

def ready (x : Row) (b : Bool) :=
  Agree 29 (ray x 33) (ray (refRow b) 33)

variable {x : Row} {b : Bool}

theorem signal (a b : Bool) : ready (seed a b) (q a b) :=
  fun i l => interior a b 33 i (by unfold edge;omega)

theorem propagate (e : ready x b) {j : Nat} (l : 29≤j) (r : j≤370) :
    Agree j (ray x (656+8*(j-29))) (ray (refRow b) (656+8*(j-29))) := by
  induction l with
  | refl => exact Terminal.remain (i:=29) e (by decide)
  | step l ih =>
    rename_i j
    obtain ⟨u,v,z⟩ := covered b j l (by omega)
    have h := ((period b).later (Nat.le_add_right 656 u)).times (j-29) j (by omega)
    have a := Terminal.remain (i:=j) (ih (by omega))
      (t:=656+u+8*(j-29)) (by omega)
    have ee : j+1-29=(j-29)+1 := by rw [Nat.add_comm j 1,Nat.add_sub_assoc l,Nat.add_comm]
    have ww : 656+u+8*(j-29)+1≤656+8*(j+1-29) := by rw [ee];omega
    exact Terminal.remain (i:=j+1) (Terminal.reset a (h.trans z)) ww

theorem full (e : ready x b) (t : Nat) (h : 3384≤t) :
    Agree 370 (ray x t) (ray (refRow b) t) :=
  Terminal.remain (i:=370) (propagate e (by decide) (Nat.le_refl _)) h

def value (b : Bool) (n : Nat) := b ^^ decide (n%2=0)

def inputsAt (x : Row) (t : Nat) (j : Int) (v : Bool) :=
  ray x t 29=v ∧ ray x t (j-2)=v ∧ ray x t (j-1)=false ∧
  ray x t j=true ∧ ray x (t+1) j=(!v)

theorem controller (e : ready x b) (n : Nat) (i : Fin 13) :
    inputsAt x (3384+4*n) (port i.val) (value b n) := by
  have l := limits i
  have h := full e (3384+4*n) (by omega)
  have y := ((period b).later (Nat.le_add_right 656 (4*(n%2)))).times
    (341+n/2)
  unfold Clock.Returns at y
  rw [show 656+4*(n%2)+8*(341+n/2)=3384+4*n by omega] at y
  have z := table b ⟨n%2,by omega⟩ i
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true] at z
  have g := (show ∀w : Bool,(!w)=true → w=false by decide) _ z.1.2
  rw [inputsAt,Carrier.advance,h _ (by omega),h _ (by omega),h _ (by omega),
    h _ (by omega),y _ (by omega),y _ (by omega),y _ (by omega),y _ (by omega),
    show (↑(port i.val):Int)-2=↑(port i.val-2:Nat) by omega,
    show (↑(port i.val):Int)-1=↑(port i.val-1:Nat) by omega,
    packed,refRow,seed,atRay,atRay,atRay,z.1.1.1,z.1.1.2,g,z.2,value]
  simp [localRule]

theorem distributed (a b : Bool) (n : Nat) (i : Fin 13) :
    inputsAt (seed a b) (3384+4*n) (port i.val) (value (q a b) n) :=
  controller (signal a b) n i

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
