import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayOrbit
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayStation

/-!
Every command can be found without a supplied time, by inspecting a
fixed patch on every tick. It includes the generated control bit and
the gated output. Later occurrences at each patch are unconstrained.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x : Tape} {n t : Nat} {b d : Bool} {v : Nat → Row} {z : Int}

namespace Monitor

def Heard (v : Nat → Row) (t : Nat) (z : Int) := ∃b d, View v t z (packet b d)

/-- A fixed patch of 28 cells over 27 ticks suffices. -/
theorem localPatch {w : Nat → Row} (h : ∀i<27,∀j<28,v (t+i) (z+↑(j:Nat))=w (t+i) (z+↑j)) :
    Heard v t z ↔ Heard w t z := by
  have equal (p : Trace) (i : Nat) (l : i+p.length≤27) :
      View v (t+i) (z+↑i) p ↔ View w (t+i) (z+↑i) p := by
    induction p generalizing i with
    | nil => rfl
    | cons q p ih =>
      rw [List.length_cons] at l
      rw [View,View,symbol,symbol,show z+↑i+1=z+↑(i+1:Nat) by omega,
          h i (by omega) i (by omega),h i (by omega) (i+1) (by omega),
          Nat.add_assoc,ih (i+1) (by omega)]
  have l : ∀b d,(packet b d).length≤27 := by decide +kernel
  exact exists_congr fun b => exists_congr fun d => by
    simpa using
      equal (packet b d) 0 (by rw [Nat.zero_add];exact l b d)

/-- Two cells in the report recover the control and the gated output. -/
theorem cells (h : View v t z (packet b d)) :
    v (t+14) (z+15)=(!b) ∧
    ((!v (t+14) (z+15)) && v (t+16) (z+16))=enabled b d := by
  have l : ∀b d,14<(packet b d).length := by decide +kernel
  have e : ∀b d,(packet b d)[14]'(l b d)=if b then cold else warm := by
    intro b d;cases b <;> cases d <;> rfl
  have f := h.nth (l b d)
  rw [e,symbol,show z+↑(14:Nat)=z+14 by rfl,show z+14+1=z+15 by omega] at f
  have c : v (t+14) (z+15)=(!b) := by
    have j : ∀m u y,trit u y=(if m then cold else warm) → y=(!m) := by decide +kernel
    exact j b _ _ f
  refine ⟨c,?_⟩
  rw [c,Bool.not_not]
  cases b
  · rfl
  have m : ∀d,16<(packet true d).length := by decide +kernel
  have g : ∀d,(packet true d)[16]'(m d)=if d then warm else hot := by
    intro d;cases d <;> rfl
  have q := h.nth (m d)
  rw [g,symbol,show z+↑(16:Nat)=z+16 by rfl] at q
  have j : ∀m u y,trit u y=(if m then warm else hot) → (true && u)=enabled true m := by
    decide +kernel
  exact j d _ _ q

theorem label (h : View v t z (packet b d)) {u e : Bool}
    (g : View v t z (packet u e)) : branch b d=branch u e := by
  have c := cells h
  have f := cells g
  have l := c.1.symm.trans f.1
  have r := c.2.symm.trans f.2
  cases b <;> cases d <;> cases u <;> cases e <;> first | rfl | contradiction

end Monitor

namespace Start
open Rule30.Complexity
open Positive (Plan Pin)
variable {α : Type}

def receiver (u : Tally.Program α) : Int := -↑(wall u)-144

def station (u : Tally.Program α) (j : Nat) : Int := receiver u-216*↑j

theorem hear (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j t : Nat) :
    Monitor.Heard (Rule30.run (board a u p)) t (station u j) ↔
      Monitor.Event (steps (seed a u p) (2+t)) (wall u+143+(2+t)+216*j) := by
  have f := natural (steps (seed a u p) 2) t
  have e := room u
  rw [steps_add _ 2]
  apply exists_congr
  intro b
  apply exists_congr
  intro d
  rw [station,receiver,show -↑(wall u)-144-216*↑j=
      (↑t:Int)-↑(wall u+143+(2+t)+216*j:Nat)+1 by omega]
  exact f.view (by omega) _

theorem first (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat)
    (c : Tally.total a u%18=0) :
    let v := Rule30.run (board a u p)
    let T := origin a u+528*j+287
    let b := phase (parity (Tally.total a u/18)) j
    let d := Positive.load a (lookup p (Tally.total a u/18+j))
    (∀t<T,¬Monitor.Heard v t (station u j)) ∧
    View v T (station u j) (Monitor.packet b d) := by
  have e := (align a u).2.1.trans c
  have g := (date a u).1
  rw [tick,e] at g
  dsimp only
  constructor
  · intro t l
    rw [hear]
    have k := (fixed u).2
    exact Monitor.before (room u) (raw a u p) e (by unfold count;omega) (by omega)
  have y := rayRoom a u
  have h := Monitor.respond (by omega : 2≤ray (wall u) (count a u)+744*j)
    (Ready.repeat (rayRoom a u) (arrive a u p) j)
  have v := ((frames a u p).next (528*j)).next 287
  have l := (date a u).2
  rw [site,c] at l
  have r := (v.view (by omega : 2≤ray (wall u) (count a u)+744*j+430) _).mpr h
  rw [show (↑(origin a u+528*j+287:Nat):Int)-↑(ray (wall u) (count a u)+744*j+430:Nat)+1=
      station u j by unfold station receiver;omega,selected a u p j] at r
  exact r

end Start

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
