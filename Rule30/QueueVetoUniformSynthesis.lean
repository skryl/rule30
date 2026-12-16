import Rule30.QueueVetoUniformCorridor

/-! The all-backward synthesis equals the width-only row.
The last drive is a fixed 10 header in increasing coordinate order.
No input-dependent trajectory is evaluated by the installer. -/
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
  · apply reverse _ _ _ g
    intro t _ k l
    rw [h _ _ (by omega)]
    exact header _ _ k
  rw [packet,Ruler.same (east _ _ _ _ _) _ _ (by omega),h _ _ (by omega),
    unfolded _ _ _ (by omega)]

theorem duration (n : Nat) : launch n+(ready n+flight n)=arrival n := by
  have t : epoch n≤power n := by
    have u := geometry n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q := smallReady n
  unfold arrival launch flight
  rw [twice]
  omega

theorem upperAt (i : Int) (h : cut w.length≤i) :
    frame (line w b) (launch w.length+ready w.length) i=pulse w b i := by
  rw [←(show slot w b+beginAt w b=launch w.length from (schedule w b).1.symm),
    Nat.add_assoc,Ruler.add _ (slot w b),clear,staged fixed w b _ _ h]
  rfl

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
    rw [line,Copper.plug,Copper.lower _ _ _ _ _ (by omega)]
    rfl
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
  start u := bottom u.tail.length+1
  data u := List.ofFn fun i : Fin (span u.tail.length) =>
    seed u.tail (u.headD false) (bottom u.tail.length+1+↑i.val)

theorem equal : source=encode := by
  have h : seed=boot := by funext v a;exact start v a
  rw [source,h]
  rfl

end Rule30.QueueVeto.Frontier.Uniform
