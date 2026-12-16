import Rule30.QueueVetoUniformSwitch

/-! Selector and first-write diagnostics correspond exactly to legitimate
alternative labels. The other orbit runs with no intervention at all,
including its earlier simulation prefix. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (change)

def moveBy (n : Nat) := shift n-↑(launch n)

theorem staged (w : Word) (b : Bool) :
    run (boot w b) (launch w.length)=Copper.place (chain w b) (moveBy w.length) := by
  rw [←start,seed]
  funext i
  have h := congrFun (transferred w b) (moveBy w.length+i)
  rw [frame,show moveBy w.length+i+↑(launch w.length)=shift w.length+i by
    unfold moveBy;omega] at h
  rw [Copper.translate,Copper.place,h]

theorem relocate {x y : Row} {t : Nat} {j : Int}
    (a : change (run x t) j true=run y t) (d : Int) :
    change (run (Copper.place x d) t) (j-d) true=run (Copper.place y d) t := by
  funext i
  have g := congrFun a (d+i)
  by_cases h : i=j-d
  · rw [h,show d+(j-d)=j by omega,change.bit] at g
    rw [h,change.bit,Copper.translate,Copper.translate,show d+(j-d)=j by omega,g]
  rw [change.other _ _ _ (by omega)] at g
  rw [change.other _ _ _ h,Copper.translate,Copper.translate,g]

theorem firstSwap (w : Word) (b : Bool) :
    change (run (boot w b) (launch w.length)) (selectorAt w.length) true=
      run (boot w (!b)) (launch w.length) := by
  rw [staged,staged,show selectorAt w.length=edge w.length-moveBy w.length by
    unfold selectorAt top crown moveBy;omega]
  exact relocate (x:=chain w b) (y:=chain w (!b)) (t:=0) (selectorSwap w b) _

theorem exchange (u v : Word) (p b : Bool) :
    let n := (u++p::v).length
    let t := inspect n u.length false
    let j := gateAt n u.length
    change (run (boot (u++p::v) b) t) j true=run (boot (u++(!p)::v) b) t := by
  have d : (u++(!p)::v).length=(u++p::v).length := by simp
  have a := staged (u++(!p)::v) b
  rw [d] at a
  dsimp only [inspect]
  rw [run_add,run_add (boot (u++(!p)::v) b),staged,a,show gateAt (u++p::v).length u.length=
    edge (u++p::v).length-7*↑u.length-7-moveBy (u++p::v).length by
      unfold gateAt selectorAt top crown moveBy;omega]
  exact relocate (chainSwap u v p b) _

theorem continuation (u v : Word) (p b : Bool) (r : Nat) :
    let n := (u++p::v).length
    let t := inspect n u.length false
    let j := gateAt n u.length
    Trace.edit (boot (u++p::v) b) t j (t+r)=run (boot (u++(!p)::v) b) (t+r) := by
  dsimp only
  rw [Trace.edit,if_neg (by omega),Nat.add_sub_cancel_left,exchange,run_add]

theorem finalDecision (u : Word) :
    let x := source.row u
    let s := first (data u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  rw [equal]
  exact decision u

end Rule30.QueueVeto.Frontier.Uniform
