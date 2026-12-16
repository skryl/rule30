import Rule30.QueueVetoDualPrepare

/-! The explicit gate compiler and the abstract moving-strip
installation give the same complete Rule 30 row. -/
namespace Rule30.QueueVeto.Frontier.Dual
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
open Repetition hiding launch
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)
open Uniform (east duration)
variable (w : Word) (b : Bool)

theorem unfolded (i : Int) (l : crown w.length≤i) :
    chain w b i=train w b i := by
  simp only [chain,train,if_neg (show ¬i<edge w.length by unfold crown at l;omega)]

theorem transferred : frame (packet w b) (launch w.length)=chain w b := by
  have h (t : Nat) (i : Int) (l : crown w.length≤i) :
      frame (chain w b) t i=train w b i := by
    rw [Ruler.same (unfolded w b) _ _ l,moving _ _ _ _ l]
  funext i
  by_cases g : i<crown w.length
  · apply Uniform.reverse _ _ _ g
    intro t _ k l
    rw [h _ _ (by omega)]
    exact header _ _ k
  rw [packet,Ruler.same (east _ _ _ _ _) _ _ (by omega),h _ _ (by omega),
    unfolded _ _ _ (by omega)]

theorem upperAt (i : Int) (h : cut w.length≤i) :
    frame (line w b) (launch w.length+ready w.length) i=pulse w b i := by
  rw [line,Ruler.same (Copper.upper _ _ _ _) _ _ h,Uniform.upperAt _ _ _ h]

theorem sameAbove (i : Int) (h : cut w.length≤i) :
    frame (packet w b) (launch w.length+ready w.length) i=
    frame (line w b) (launch w.length+ready w.length) i := by
  rw [upperAt w b _ h,Ruler.add,transferred]
  by_cases a : 0≤i
  · exact released _ _ _ (by omega)
  rw [prepared _ _ _ (by omega),low _ _ h,(release w b).1 _ (by omega)]

theorem synthesis : packet w b=line w b := by
  have a : frame (packet w b) (arrival w.length)=frame (line w b) (arrival w.length) := by
    funext i
    by_cases h : cut w.length≤i
    · rw [←duration,←Nat.add_assoc,Ruler.add _ (launch _+ready _),
        Ruler.add (line w b) (launch _+ready _)]
      exact Ruler.same (sameAbove w b) _ _ h
    conv => lhs;rw [←duration,Ruler.add,transferred,stockAt _ _ _ (by omega)]
    rw [line,Copper.lower _ _ _ _ _ (by omega)]
  apply Classical.byContradiction
  intro g
  obtain ⟨i,d⟩ := exists_rightmost (r:=crown w.length) g (by
    intro k l
    rw [packet,east _ _ _ _ _ _ (by omega),unfolded _ _ _ (by omega),upper _ _ _ (by omega)])
  exact (Ruler.front d (arrival w.length)).1 (congrFun a i)

theorem start : seed w b=boot w b := by rw [seed,synthesis,boot]

def source : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start u := floor u.tail.length+1
  data u := List.ofFn fun i : Fin (width u.tail.length) =>
    seed u.tail (u.headD false) (floor u.tail.length+1+↑i.val)

theorem equal : source=encode := by
  have h : seed=boot := by funext v a;exact start v a
  rw [source,h]
  rfl

theorem finalDecision (u : Word) :
    let x := source.row u
    let s := first (data u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  rw [equal]
  exact decision u

end Rule30.QueueVeto.Frontier.Dual
