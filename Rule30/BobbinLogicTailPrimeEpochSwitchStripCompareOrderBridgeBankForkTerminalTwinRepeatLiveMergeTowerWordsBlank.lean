import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsLoad

/-! Fixed periodic backgrounds for the loaded words. A phase
loading is an ordinary finite patch between the periodic source
and a blank eastern exterior. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

def blank : Row := fun _ => false

def row (a b c d : Bool) := outlet a b c d blank

def prepare (a b c d : Bool) (m u : Nat) (w : Word) :=
  load (row a b c d) half m u w

theorem fixed :
    ∃k v : Nat,0<v ∧ ∀a b c d : Bool,∀m u : Nat,∀w : Word,∀j : Int,j≤ -↑k →
      prepare a b c d m u w (j-↑v)=prepare a b c d m u w j := by
  obtain ⟨k,v,h,_,f⟩ := Merge.west
  refine ⟨k+5085,v,h,?_⟩
  intro a b c d m u w j l
  have g : Agree (53202-↑k) (Order.shift (four a b c d blank) (-↑v))
      (four a b c d blank) := by
    intro i r
    rw [Order.shift,show -↑v+i=i-↑v by omega]
    exact f _ _ _ _ _ _ r
  have t := g.after (span+u) (58287+j) (by omega)
  rw [Order.translate,Order.shift,show -(↑v:Int)+(58287+j)=58287+(j-↑v) by omega] at t
  have x := base a b c d blank
  rw [prepare,row,west x _ _ _ _ (by omega),west x m u w j (by omega),
    outlet,original,original]
  exact t

private theorem away {x : Row} (g : ∀i : Int,58287<i → x i=false)
    (t : Nat) (j : Int) (l : 58287+2*↑t<j) : ray x t j=false := by
  induction t generalizing j with
  | zero => simp [ray,Rule30.run,g j (by omega)]
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem east (a b c d : Bool) (m u : Nat) (w : Word) (j : Int)
    (l : 2*↑(span+chosen (row a b c d) half m u w:Nat)<j) :
    prepare a b c d m u w j=false := by
  have g : ∀i : Int,58287<i → four a b c d blank i=false :=
    fun i h => blankSide a b c d blank i h
  unfold row at l
  rw [prepare,load,row,outlet,original]
  apply away g
  unfold outlet at l
  omega

theorem loaded (a b c d : Bool) (m u : Nat) (w : Word) :
    let y := row a b c d
    let x := prepare a b c d m u w
    Base x half ∧ (∀n : Nat,rank x half n=rank y half n) ∧
      (∀i : Nat,i<m → x (rank y half i)=w i) ∧ Agree (-1) x (ray y u) := by
  have h := base a b c d blank
  exact ⟨Tower.later h _,unchanged h m u w,current h m u w,west h m u w⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
