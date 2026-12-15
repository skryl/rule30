import Rule30.DoubleTapeTritScript

/-! A physical bit selects a stationary instruction even after
an arbitrary computation. The zero train is long enough to rule
out spurious hits all the way back to the initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
open Ruler Receiver.Wave.Dispatch Routing.Op
open Station.Port (focus depth Strip)
set_option Elab.async false

def arm (d : Nat) (p : Bool) (a : PC) (y : Row) := Loop.pad d (feed p a y)
def delay (d : Nat) := 8*d+404

def Ready (x : Row) (t d : Nat) (p : Bool) (a : PC) (q : Bool) (y : Row) :=
  ∃ r : Row, LeftEq r (arm d p a y) ∧ r 0=q ∧ r 1=true ∧
    run x t=focus r d ∧ (d=83 ∨ 608≤d)

variable {x y : Row} {p q : Bool} {a : PC} {t d w i : Nat}
variable {P : Three.Program} {h : Option Nat}

theorem Ready.hit (f : Ready x t d p a q y) :
    ∃ u, Hit (run x (t+8*d)) y p a q u := by
  obtain ⟨r,l,b,g,e,s⟩ := f
  rw [run_add,e,Station.Port.focus.later]
  have u : LeftEq (Loop.later r d) (feed p a y) ∧
      ∃ v, Fits (Loop.later r d) 0 305 (packet (r 0) v) := by
    rcases s with rfl|lo
    · exact Ring.ready l g
    exact Loop.pad.ready l g lo
  rw [b] at u
  obtain ⟨left,v,pack⟩ := u
  exact ⟨v,left,pack⟩

theorem Ready.arrive (f : Ready x t d p a q y) :
    Three.Down (run x (t+delay d)) y ∧ Three.Mode (run x (t+delay d)) (apply p a q) := by
  obtain ⟨_,e⟩ := f.hit
  rw [delay,←Nat.add_assoc,run_add]
  exact e.send

theorem Ready.physical (f : Ready x t d p a q y) :
    let z := run x (t+8*d)
    z (-1)=p ∧ z (-8)=decide (a≠1) ∧ z (-7)=decide (a≠2) ∧ z 0=q ∧
      Three.read (run x (t+delay d))=apply (z (-1)) (pc z) (z 0) := by
  obtain ⟨_,e⟩ := f.hit
  dsimp only
  rw [delay,←Nat.add_assoc,run_add x (t+8*d)]
  exact ⟨e.read.1,e.read.2.1,e.read.2.2.1,e.read.2.2.2.2,e.physical⟩

theorem Ready.prior (f : Ready x t d p a q y) (wide : 13*((t+7)/8)+4≤d) (lt : w<t+8*d) :
    ¬Three.Drive (run x w) 0 := by
  by_cases near : t+8*d<w+30
  · obtain ⟨_,e⟩ := f.hit
    rw [show t+8*d=w+(t+8*d-w) by omega,run_add] at e
    exact e.before (by omega) (by omega)
  obtain ⟨r,l,_,_,eq,_⟩ := f
  have strip : Strip r d := Strip.ofPad (y:=feed p a y) l
  intro a
  have hit := key a
  by_cases before : w<t
  · exact strip.past (t:=t-w) (x:=run x w)
      (by rw [←run_add,show w+(t-w)=t by omega,eq]) (by omega) excluded hit
  rw [show w=t+(w-t) by omega,run_add,eq] at hit
  exact strip.quiet (by omega : w-t+30≤8*d) excluded hit

theorem Ready.clock (f : Ready x t d p a q (script P h)) (wide : 13*((t+7)/8)+4≤d)
    (z : PC) (w : Nat) :
    (Three.bell z).fires (run x w) ↔
      ∃ i, valid h i ∧ w=t+delay d+3232*i ∧ Three.eval P (apply p a q) i=z := by
  unfold delay
  by_cases early : w<t+8*d
  · apply iff_of_false _ (by rintro ⟨_,_,_,_⟩;omega)
    rw [Three.bell.hit,Three.alarm.hit]
    exact fun g => f.prior wide early g.2.1
  obtain ⟨_,e⟩ := f.hit
  rw [show w=t+8*d+(w-(t+8*d)) by omega,run_add x (t+8*d),e.clock]
  exact exists_congr (fun _ => and_congr Iff.rfl (and_congr (by omega) Iff.rfl))

theorem Ready.sample (f : Ready x t d p a q (script P h)) (hi : valid h i) :
    Three.read (run x (t+delay d+3232*i))=Three.eval P (apply p a q) i := by
  rw [run_add x (t+delay d)]
  exact read f.arrive.1 f.arrive.2 hi

theorem Ready.change (f : Ready x t d p a q y) :
    Ready (Recurrent.toggle (run x t) (8*d)) 0 d p a (!q) y := by
  obtain ⟨r,l,b,g,e,s⟩ := f
  refine ⟨Recurrent.toggle r 0,?_,?_,?_,?_,s⟩
  · intro j hi
    rw [Recurrent.toggle,if_neg (by omega),l j hi]
  · rw [Recurrent.toggle,if_pos rfl,b]
  · rw [Recurrent.toggle,if_neg (by decide),g]
  funext j
  rw [run,e,Recurrent.toggle,focus,shift,focus,shift,Recurrent.toggle]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem Ready.pivotal (f : Ready x t d p a q (script P h)) (z : PC) (w : Nat) :
    (Three.bell z).fires (run (Recurrent.toggle (run x t) (8*d)) w) ↔
    ∃ i, valid h i ∧ w=delay d+3232*i ∧ Three.eval P (apply p a (!q)) i=z := by
  have wide : 13*((0+7)/8)+4≤d := by
    obtain ⟨_,_,_,_,_,d0|d0⟩ := f <;> omega
  rw [f.change.clock wide,Nat.zero_add]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
