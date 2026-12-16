import Rule30.QueueVetoConvoyResponse

/-! Test all four settings of the two independent diagnostic
switches on the final delivery. The first alarm, if any, still
has the exact physical date and is still read at sites zero and one. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CyclicScan
open Watched (alarm)

variable (b : Bool) (n : Nat) (p q : Bool)

def target := 41*(↑(links b n):Int)
def lag := wait (kind (last b n).g)
def decisionBit := value ((!b) ^^ p) (b ^^ q)

theorem timeSplit :
    meetAt (last b n)+lag b n=(last b n).atWire ∧
    lag b n<links b n ∧ (last b n).endAt<links b n := by
  unfold meetAt lag links Slot.atWire Slot.endAt duration;omega

theorem finalResponse :
    let x := run (received b n p q) (lag b n)
    Coupler.Panel x (target b n) ∧ x (target b n+31)=decisionBit b p q := by
  let w := last b n
  have e (i : Int) : run (received b n p q) (lag b n) (target b n+i)=
      w.finalRow p q (w.j-31+i) := by
    rw [←received_eq]
    congr 1
    unfold target point shift Slot.station w;omega
  obtain ⟨g,z⟩ := w.reply p q
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [Int.sub_eq_add_neg,e,←Int.sub_eq_add_neg]
    exact g.1 i
  · intro i l
    rw [Int.add_assoc,e,←Int.add_assoc]
    exact g.2 _ l
  rw [e,Int.sub_add_cancel,z,(finalPair n b).1,(finalPair n b).2];rfl

theorem preludeSilent (t : Nat) (l : t<meetAt (last b n)) :
    ¬alarm.fires (diagnostic b n p q t) := by
  let w := last b n
  rw [diagnostic]
  split
  · exact noPremature n b t (by have := (timeSplit b n).1;unfold due;omega)
  rename_i a
  rw [atZero]
  have y : Coupler.Panel (run (outgoing b n p) w.endAt) (target b n) := by
    rw [Slot.endAt,duration,run_add]
    exact (finalResponse b n p false).1
  obtain ⟨_,_,_,e⟩ := Copper.clean y.1 (timeSplit b n).2.2
  rw [target,Int.sub_self] at e
  exact e _ (by unfold w Slot.endAt duration;unfold meetAt at l;omega)

theorem atDate (h : decisionBit b p q=false) :
    alarm.fires (diagnostic b n p q (due b n)) ∧
    ∀t<due b n,¬alarm.fires (diagnostic b n p q t) := by
  obtain ⟨z,y⟩ := finalResponse b n p q
  obtain ⟨d,f,_⟩ := timeSplit b n
  have a := (Copper.announce z (Copper.clean z.1 f) (y.trans h)).1
  rw [target,Int.sub_self] at a
  constructor
  · rw [diagnostic]
    rw [if_neg (by unfold due Slot.atWire;omega),if_neg (by unfold due;omega),atZero,
      show due b n-meetAt (last b n)=lag b n+(72+129*links b n) by unfold due;omega]
    exact a.1
  intro t l
  by_cases g : t<meetAt (last b n)
  · exact preludeSilent b n p q t g
  rw [diagnostic]
  rw [if_neg (by unfold meetAt at g;omega),if_neg g,atZero]
  exact a.2 _ (by unfold due at l;omega)

theorem veto (h : decisionBit b p q=true) (t : Nat) :
    ¬alarm.fires (diagnostic b n p q t) := by
  by_cases g : t<meetAt (last b n)
  · exact preludeSilent b n p q t g
  rw [diagnostic]
  rw [if_neg (by unfold meetAt at g;omega),if_neg g,atZero]
  obtain ⟨z,y⟩ := finalResponse b n p q
  by_cases u : t-meetAt (last b n)<lag b n
  · obtain ⟨_,_,_,e⟩ := Copper.clean z.1 (timeSplit b n).2.1
    rw [target,Int.sub_self] at e
    exact e _ u
  rw [show t-meetAt (last b n)=lag b n+(t-meetAt (last b n)-lag b n) by omega,run_add]
  have m := (z.block (y.trans h)).1 (links b n)
  rw [target,Int.sub_self] at m
  exact m _

theorem diagnostics :
    (∃t,alarm.fires (diagnostic b n p q t)) ↔ p=b ∧ q=b := by
  have f : decisionBit b p q=false ↔ p=b ∧ q=b := by
    cases b <;> cases p <;> cases q <;> decide
  rw [←f]
  constructor
  · rintro ⟨t,h⟩
    exact Bool.eq_false_iff.mpr (fun e => veto b n p q e t h)
  exact fun h => ⟨_,(atDate b n p q h).1⟩

end Rule30.QueueVeto.Convoy
