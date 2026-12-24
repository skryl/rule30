import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutWires

/-! A moving boundary with two literal inputs. If the guard
input is high, the data pin can affect only the last four
cells at the advancing right edge. With both inputs low the
same two OR values are sent into the interior. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)

def q (a b : Bool) := (!a) && b

def shape (x : Row) (i : Int) (a b u : Bool) :=
  x i=u ∧ x (i+1)=(!(u && a)) ∧ x (i+2)=(u && a) ∧
  x (i+3)=(a ^^ (u && a && b)) ∧ x (i+4)=(a && b) ∧
  ∀j : Int,i+4<j → x j=false

theorem values : ∀a b u : Bool,
    let p := u && a
    let r := a ^^ (u && a && b)
    let z := a && b
    localRule u (!p) p=(!u) ∧
    localRule (!p) p r=(!((!u) && a)) ∧
    localRule p r z=((!u) && a) ∧
    localRule r z false=(a ^^ ((!u) && a && b)) ∧
    localRule z false false=z := by decide

variable {x y : Row} {i : Int} {a b c d u : Bool} {t : Nat}

theorem nextShape (g : shape (ray x t) i a b u) :
    shape (ray x (t+1)) (i+2) a b (!u) := by
  obtain ⟨p,r,s,w,z,e⟩ := g
  unfold shape
  rw [show i+2+1=i+3 by omega,show i+2+2=i+4 by omega,
    show i+2+3=i+5 by omega,show i+2+4=i+6 by omega]
  have v := values a b u
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Carrier.advance,show i+2-2=i by omega,show i+2-1=i+1 by omega,p,r,s]
    exact v.1
  · rw [Carrier.advance,show i+3-2=i+1 by omega,show i+3-1=i+2 by omega,r,s,w]
    exact v.2.1
  · rw [Carrier.advance,show i+4-2=i+2 by omega,show i+4-1=i+3 by omega,s,w,z]
    exact v.2.2.1
  · rw [Carrier.advance,show i+5-2=i+3 by omega,show i+5-1=i+4 by omega,w,z,
      e _ (by omega)]
    exact v.2.2.2.1
  · rw [Carrier.advance,show i+6-2=i+4 by omega,z,e _ (by omega),e _ (by omega)]
    exact v.2.2.2.2
  intro j l
  rw [Carrier.advance,e _ (by omega),e _ (by omega),e _ (by omega)]
  rfl

theorem sealed (p : shape x i a b u) (j : Int) (l : i<j) (h : j≤i+2) :
    (x (j-1) || x j)=true := by
  obtain ⟨f,g,v,_⟩ := p
  have z : j=i+1 ∨ j=i+2 := by omega
  rcases z with rfl|rfl
  · rw [show i+1-1=i by omega,f,g]
    cases u <;> cases a <;> decide
  rw [show i+2-1=i+1 by omega,g,v]
  cases u <;> cases a <;> decide

theorem step (p : shape (ray x t) i a b u) (r : shape (ray y t) i c d u)
    (e : Agree i (ray x t) (ray y t)) :
    Agree (i+2) (ray x (t+1)) (ray y (t+1)) := by
  intro j l
  by_cases h : j≤i
  · have v := e.after 1 j h
    rwa [←Carrier.add,←Carrier.add] at v
  rw [Carrier.advance,Carrier.advance,e _ (by omega),localRule,localRule,
    sealed p j (by omega) l,sealed r j (by omega) l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
