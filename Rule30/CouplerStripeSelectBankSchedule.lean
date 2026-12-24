import Rule30.CouplerStripeSelectGatePins
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource

/-! An ordinary final block forwards the address unchanged.
The extra space lets the entire earlier two-wire history be
compiled independently of the actual initial address. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Gate (Op)
open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)

def last : Record := ⟨true,false,false⟩

def endBlock (n : Nat) := Op.put n last

def padding (xs : List Op) := 6-Gate.elapsed xs%7

def program (xs : List Op) := xs++[endBlock (padding xs)]

def time (xs : List Op) := Gate.elapsed (program xs)

theorem addTime (xs ys : List Op) :
    Gate.elapsed (xs++ys)=Gate.elapsed xs+Gate.elapsed ys := by
  induction xs with
  | nil => simp [Gate.elapsed]
  | cons a xs ih => rw [List.cons_append,Gate.elapsed,ih,Gate.elapsed,Nat.add_assoc]

theorem aligned (xs : List Op) :
    time xs=Gate.elapsed xs+64*(7-Gate.elapsed xs%7) ∧ time xs%7=0 := by
  rw [time,program,addTime,Gate.elapsed,Gate.elapsed,endBlock,Gate.ticks,delay,padding]
  omega

theorem unchanged (xs : List Op) (n : Nat) (b : Bool) :
    Gate.follow (xs++[endBlock n]) b=Gate.follow xs b := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons a xs ih => rw [List.cons_append,Gate.follow,Gate.follow,ih]

theorem ample (xs : List Op) (n : Nat) : 129≤Gate.size (xs++[endBlock n]) := by
  induction xs with
  | nil =>
    have l := large n
    rw [List.nil_append,endBlock,Gate.size,Gate.size,port]
    omega
  | cons a xs ih =>
    rw [List.cons_append]
    cases a with
    | put m r =>
      rw [Gate.size,port];omega
    | recall u v p =>
      have l := large u
      rw [Gate.size,Return.place,port,port];omega
    | combine u v r f =>
      rw [Gate.size,port,port];omega

theorem ahead (a : Op) (xs : List Op) (n : Nat) :
    2*↑(Gate.ticks a)<Gate.size (a::(xs++[endBlock n])) := by
  have u := ample xs n
  cases a with
  | put m r => rw [Gate.ticks,Gate.size,port];omega
  | recall i j p => rw [Gate.ticks,Return.wait,Gate.size,Return.place,port,port];omega
  | combine i j r f => rw [Gate.ticks,Gate.size,port,port];omega

theorem direct (x : Row) (t : Nat) : line x 0 t=(right x t 1,right x t 2) := by
  unfold line Strip.Head.Train.Compare.Order.Bridge.pair
  simp [shift,Strip.Head.Train.Compare.Order.Bridge.site,right,Int.add_comm]

theorem early {x y : Row} {b c : Bool} {xs : List Op}
    (h : Gate.Has x xs b) (g : Gate.Has y xs c)
    {t : Nat} (z : 2*↑(t+1:Nat)<Gate.size xs) :
      line x 0 t=line y 0 t := by
    rw [direct,direct]
    have e (j : Int) (u : 0≤j) (v : j≤2) : right x t j=right y t j := by
      exact (Code.cone h.lower _ _ u (by omega)).trans (Code.cone g.lower _ _ u (by omega)).symm
    exact Prod.ext (e 1 (by decide) (by decide)) (e 2 (by decide) (by decide))

theorem still {x y : Row} {b c : Bool} (xs : List Op) (n : Nat)
    (h : Gate.Has x (xs++[endBlock n]) b) (g : Gate.Has y (xs++[endBlock n]) c)
    (t : Nat) (l : t<Gate.elapsed (xs++[endBlock n])) :
    line x 0 t=line y 0 t := by
  induction xs generalizing x y b c t with
  | nil =>
    apply early h g
    rw [List.nil_append,endBlock,Gate.elapsed,Gate.elapsed,Gate.ticks] at l
    rw [List.nil_append,endBlock,Gate.size,Gate.size,port]
    omega
  | cons a xs ih =>
    rw [List.cons_append] at h g
    rw [List.cons_append,Gate.elapsed] at l
    by_cases u : t<Gate.ticks a
    · apply early h g
      have z := ahead a xs n
      omega
    have f := ih (Gate.step h) (Gate.step g) (t-Gate.ticks a) (by omega)
    rw [direct,direct,←Switch.Register.add,←Switch.Register.add,
      show Gate.ticks a+(t-Gate.ticks a)=t by omega] at f
    rw [direct,direct]
    exact f

theorem finished {x : Row} {b : Bool} (xs : List Op)
    (h : Gate.Has x (program xs) b) :
    Command (right x (time xs)) 1 (Gate.follow xs b) ∧
    Window (right x (time xs)) 1 (!Gate.follow xs b) (!Gate.follow xs b) := by
  have f := Gate.route xs [endBlock (padding xs)] b h
  rw [Gate.Has,endBlock,Gate.size,Gate.tape,Gate.size] at f
  have e := (f.ready (by decide)).contact
  have p : time xs=Gate.elapsed xs+delay (padding xs) := by
    rw [time,program,addTime,endBlock,Gate.elapsed,Gate.elapsed,Gate.ticks,Nat.add_zero]
  rw [p,Switch.Register.add]
  rw [show emit last (Gate.follow xs b)=Gate.follow xs b by cases Gate.follow xs b <;> rfl,
    show left last (Gate.follow xs b)=(!Gate.follow xs b) by cases Gate.follow xs b <;> rfl,
    show other last (Gate.follow xs b)=(!Gate.follow xs b) by cases Gate.follow xs b <;> rfl] at e
  exact e

end Rule30.WriteChain.Select.Bank
