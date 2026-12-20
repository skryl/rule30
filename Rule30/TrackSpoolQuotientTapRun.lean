import Rule30.TrackSpoolQuotientTapRead
import Rule30.LampStopOctaveCycle

/-!
A single generated bit can be changed without damaging the clock
of the rest of the machine. The proof restores the literal unread
western suffix after the intervention.
-/
namespace Rule30.TrackSpool.Quotient.Tap
open LampStop
open LampStop.Octave
open Grid.Revisit.PhaseCounter
open HiddenTile (Strip)
set_option maxHeartbeats 2200000

variable {x w : Row} {j : Int} {i : S} {b u : Bool}

def changed (x : Row) (j : Int) := Wheel.Edit.flip (run x 63) (j-4)

theorem shows (a : Edge x j .a i) (h : ∀r,r<j → x r=Octave.block (test b) j w r) :
    run x 63 (j-4)=(b && decide (i=0)) := by
  apply visible (b:=b) (i:=i)
  apply read a
  intro k l
  rw [h _ (by omega),Octave.block,placePart,load,if_neg (by omega),
    show (j-1194+↑k-(j-1194)).toNat=k by omega]
  cases b <;> rfl

theorem first (a : Edge x j .a (start u))
    (h : ∀r,r<j → x r=placePart .ag j w r) :
    Edge (run (changed x j) 834) (j-297) .g (target u) ∧
    ∀r,r<j-297 → run (changed x j) 834 r=w r := by
  have v : Strip x (j-1194) 1194 (prep true) := by
    intro r l
    rw [h _ (by omega),placePart,load,if_neg (by omega),
      show (j-1194+↑r-(j-1194)).toNat=r by omega]
    rfl
  have z := onward (write (read a v))
  have d := Wheel.move (k:=30) (t:=834) (r:=Lane.g.offset (target u)) z (by decide)
  rw [show j-1131+↑(834:Nat)=j-297 by omega] at d
  refine ⟨d,?_⟩
  have old := traverse (a:=.ag) a v (verified .ag (start u))
  rw [show Part.ag.cost+Part.ag.dst.offset (Part.ag.send (start u))=
      63+(834+Lane.g.offset (Part.ag.send (start u))) by
      simp only [Part.cost,Part.dst];omega] at old
  have c := Wheel.move (k:=80) old (by decide)
  rw [show j-1194+↑(63:Nat)=j-1131 by omega] at c
  have g : ∀r,r<j-1131 → changed x j r=run x 63 r := by
    intro r l
    rw [changed,Wheel.Edit.flip,HiddenTile.Cascade.set,if_neg (by omega)]
  have k := Wheel.Edit.intact (t:=834) g (p:=80) (fun n l => z.1 n (by unfold elapsed;omega))
    (fun n l => c.1 n (by omega))
  intro r l
  rw [k _ (by omega),←run_add]
  exact (pass (a:=.ag) a h).2 r (by simp only [Part.port,Part.cost];omega)

theorem exchange (a : Edge x j .a (start u))
    (h : ∀r,r<j → x r=Octave.block .s34 j w r) :
    Edge (run (changed x j) 3489) (j-1224) .a (target u) ∧
    ∀r,r<j-1224 → run (changed x j) 3489 r=w r := by
  change ∀r,r<j → x r=placePart .ag j
    (placePart .ga (Part.ag.port j)
      (placePart .ab (Part.ga.port (Part.ag.port j))
        (placePart .ba (Part.ab.port (Part.ga.port (Part.ag.port j))) w))) r at h
  have p : Part.ag.port j=j-297 := by simp only [Part.port,Part.cost];omega
  rw [p] at h
  obtain ⟨f,g⟩ := first a h
  obtain ⟨c,d⟩ := pass (a:=.ga) f g
  obtain ⟨e,l⟩ := pass (a:=.ab) c d
  obtain ⟨o,s⟩ := pass (a:=.ba) e l
  have r : Part.ba.port (Part.ab.port (Part.ga.port (j-297)))=j-1224 := by
    simp only [Part.port,Part.cost];omega
  rw [r,←run_add,←run_add,←run_add] at o s
  exact ⟨o,s⟩

end Rule30.TrackSpool.Quotient.Tap
