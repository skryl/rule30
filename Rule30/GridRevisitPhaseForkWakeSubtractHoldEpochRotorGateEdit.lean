import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGate

/-!
The zero command is an actual cell. Clearing it at tick 148 forces
the high register to hold, even across the wraparound from zero.
The original lower three bits continue to evolve in either case.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open LampStop.Octave.Half.Band (Idle)
set_option maxHeartbeats 2500000

def suppress (x : Row) (j : Int) := put (frame x 148) (j-21) false
def Supply (x : Row) (j : Int) := ∀t,Idle free x j t

variable {x y : Row} {j : Int} {w : Word}

theorem Supply.tail (h : Supply x j) (m : Nat) : Supply (frame x (272*m)) j := by
  intro n i l
  obtain ⟨q,z,e⟩ := h (272*m+n) (272*m+i) (by omega)
  rw [Ruler.add] at z
  refine ⟨q,z,?_⟩
  rw [e,free,Switch.drive,Switch.drive,if_pos rfl,if_pos rfl,Table.clock,Table.clock,
    show (25+(272*m+i))%68=(25+i)%68 by omega]

theorem Supply.congr (h : Supply x j) (e : ∀i,j≤i → y i=x i) : Supply y j := by
  intro n i l
  obtain ⟨q,z,g⟩ := h n i l
  refine ⟨q,?_,g⟩
  intro u b
  rw [Ruler.same e _ _ (by omega)]
  exact z u b

theorem At.force (h : At x j w) (g : Idle free x j 272) :
    Strip (suppress x j) (j-22) 22 w.clear := by
  have z : Strip (frame x 148) (j-22) 22 (w.layer 148) :=
    fly h w.spec.1 (fun i b => g i (by omega))
  intro i l
  rw [suppress,put,z i l,w.cleared.2.2 ⟨i,l⟩]
  simp only [show (j-22+↑i=j-21) ↔ i=1 by omega]

theorem shifted (g : Idle free x j 272) :
    Idle (fun t=>free (148+t)) (suppress x j) j 124 := by
  intro t l
  obtain ⟨q,z,e⟩ := g (148+t) (by omega)
  rw [Ruler.add] at z
  refine ⟨q,?_,e⟩
  intro i u
  rw [Ruler.same (a:=j) (x:=suppress x j) (y:=frame x 148)
    (fun p b=>by rw [suppress,put,if_neg (by omega)]) _ _ (by omega)]
  exact z i u

theorem At.hold (h : At x j w) (g : Idle free x j 272) :
    frame (suppress x j) 124 (j-22)=w.high := by
  have e : Strip (frame (suppress x j) 124) (j-22) 22 w.tail :=
    fly (h.force g) w.cleared.1 (shifted g)
  have a := e 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  exact a.trans w.cleared.2.1

theorem intact (x : Row) (j : Int) (n : Nat) (i : Int) (l : j-21<i) :
    frame (suppress x j) n i=frame x (148+n) i := by
  rw [Ruler.add]
  apply Ruler.same (a:=j-20) _ _ _ (by omega)
  intro p b
  rw [suppress,put,if_neg (by omega)]

theorem At.command (h : At x j w) (g : Supply x j) (m : Nat) :
    let v := w.roll m
    let y := frame x (272*m)
    At y j v ∧ y (j-22)=v.high ∧
      frame y 148 (j-21)=decide (v.low.value=0) ∧
      frame y 272 (j-22)=(v.high ^^ decide (v.low.value=0)) ∧
      frame (suppress y j) 124 (j-22)=v.high := by
  have a := h.loop (g (272*m)) (Nat.le_refl _)
  have b := g.tail m 272
  exact ⟨a,a.high,(a.read b).2.1,(a.read b).2.2.high,a.hold b⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
