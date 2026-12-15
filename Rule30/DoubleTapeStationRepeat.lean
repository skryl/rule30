import Rule30.DoubleTapeStationPhase
import Rule30.DoubleTapeStationPast

/-! Arm a fixed, recurring detector from an arbitrary guarded bit.
The receiver sees no history except the bit and its guard. It
accepts on all ticks of a 606-tick progression, or never. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler
set_option Elab.async false

variable {x y : Row} {n t : Nat} {b p q u : Bool}

theorem Phase.Active.source (h : Phase.Active (run x t) b q) : Pulse.eventuallyRepeats x := by
  apply Pulse.half_period (t+606) t 606 (-611-↑t) (by decide)
  intro j lo
  have a := h.cycle.1 (j+↑t+611) (by omega)
  have v := h.1 (j+↑t+611) (by omega)
  rw [shift,show j+↑t+611+ -5=j+↑(t+606:Nat) by omega,←run_add] at a
  rw [shift,show j+↑t+611+ -5=j+↑(606:Nat)+↑t by omega] at v
  exact a.trans v.symm

namespace Port

theorem Hit.active (h : Hit x Phase.wire p q u) :
    Phase.Active (run x 303) false (act p q) :=
  ⟨h.send.1,false,h.send.2⟩

theorem Hit.clock (h : Hit x Phase.wire p q u) (v : Nat) :
    alarm.fires (run x v) ↔ p≠q ∧ ∃ k, v=303+606*k := by
  by_cases early : v<303
  · exact iff_of_false (h.quiet ⟨_,h.active.feed⟩ early) (by rintro ⟨_,_,_⟩;omega)
  rw [show v=303+(v-303) by omega,run_add,h.active.detect]
  exact and_congr (by cases p <;> cases q <;> decide) (exists_congr (fun _ => by omega))

theorem Wired.active (h : Wired y n p Phase.wire) (atEnd : run x t=focus y n) :
    Phase.Active (run x (t+wait n)) false (act p (y 0)) := by
  obtain ⟨_,a⟩ := h.hit
  rw [run_add,atEnd,wait,run_add]
  exact a.active

theorem Wired.clock (h : Wired y n p Phase.wire) (atEnd : run x t=focus y n)
    (wide : 13*((t+7)/8)+4≤n) (v : Nat) :
    alarm.fires (run x v) ↔ p≠y 0 ∧ ∃ k, v=t+wait n+606*k := by
  unfold wait
  by_cases early : v<t
  · exact iff_of_false (h.prior atEnd wide early) (by rintro ⟨_,_,_⟩;omega)
  rw [show v=t+(v-t) by omega,run_add,atEnd]
  by_cases pad : v-t<8*n
  · exact iff_of_false (h.pad pad) (by rintro ⟨_,_,_⟩;omega)
  obtain ⟨_,a⟩ := h.hit
  rw [show v-t=8*n+(v-t-8*n) by omega,run_add,a.clock]
  exact and_congr Iff.rfl (exists_congr (fun _ => by omega))

theorem Wired.header (h : Wired y n p Phase.wire) (atEnd : run x t=focus y n)
    (v : Bool) (w : Nat) :
    let z := run x (t+8*n)
    z (-7)=p ∧ z 0=y 0 ∧
      (alarm.fires (run (edit z v) w) ↔ v≠y 0 ∧ ∃ k, w=303+606*k) := by
  obtain ⟨_,a⟩ := h.hit
  dsimp only
  rw [run_add,atEnd]
  exact ⟨a.read.1,a.read.2,(a.edit v).clock w⟩

theorem Wired.input (h : Wired y n p Phase.wire) (atEnd : run x t=focus y n) (w : Nat) :
    let z := run x t
    let changed := Recurrent.toggle z (8*n)
    z (8*n)=y 0 ∧ z (8*n+1)=true ∧
      (alarm.fires (run changed w) ↔ p=y 0 ∧ ∃ k, w=wait n+606*k) := by
  let r := write y (!y 0)
  have f : Wired r n p Phase.wire := by
    refine ⟨?_,h.2⟩
    intro i hi
    exact (if_neg (by omega : i≠0) : r i=y i).trans (h.1 i hi)
  have eq : Recurrent.toggle (run x t) (8*n)=focus r n := by
    funext i
    simp only [atEnd,Recurrent.toggle,focus,r,write,shift]
    split
    · rw [if_pos (by omega),show i+ -↑(8*n:Nat)=0 by omega]
    rw [if_neg (by omega)]
  dsimp only
  rw [eq,atEnd,focus,shift,shift,show 8*(n:Int)+ -↑(8*n:Nat)=0 by omega,
    show 8*(n:Int)+1+ -↑(8*n:Nat)=1 by omega]
  refine ⟨rfl,h.2.1,?_⟩
  rw [f.clock (x:=focus r n) (t:=0) rfl (by obtain a|a := f.2.2 <;> omega),
    Nat.zero_add]
  exact and_congr (by simp [r,write]) Iff.rfl

end Port
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
