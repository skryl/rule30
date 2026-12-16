import Rule30.CompassBellApertureSevenSoundPortRivetReefFlow

/-! Both contact and verdict have their own short horizontal
markers. The verdict marker uses no part of the output. The
fixed word 0010 appears on the first loss of a high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def contact (x : Row) := x (-3) && !x (-2) && !x (-1)
def gate (x : Row) := x (-4) && !x (-3) && !x (-2) && x (-1)
def pulse (x : Row) := gate x && x 0
def warn (x : Row) := contact x && read x

structure Rhythm (x : Row) (t : Nat) : Prop where
  enter : contact x=decide (t%13=0)
  due : gate x=decide (t%13=4)
  high : pulse x=decide (t%13=4)
  silent : ¬Sound.alarmBit.fires x

structure Report (x : Row) (b : Bool) : Prop where
  fresh : contact x=false
  marker : gate x=true
  out : x 0=(!b)
  alarm : Sound.alarmBit.fires x ↔ b=true

variable {x : Row} {t : Nat}

theorem shape (h : Lower x 0 (8+t)) : Rhythm x t := by
  have tab : ∀i : Fin 13,let f:=ground (8+i.val)
      (f 3 && !f 2 && !f 1)=decide (i.val=0) ∧
      (f 4 && !f 3 && !f 2 && f 1)=decide (i.val=4) ∧
      (f 4 && !f 3 && !f 2 && f 1 && f 0)=decide (i.val=4) := by decide +kernel
  have e := tab ⟨t%13,by omega⟩
  have l : Lower x 0 (8+t%13) := h.phase (by omega)
  have a : ground (8+t%13) 0=x 0 := (l 0).symm
  have b : ground (8+t%13) 1=x (-1) := (l 1).symm
  have c : ground (8+t%13) 2=x (-2) := (l 2).symm
  have d : ground (8+t%13) 3=x (-3) := (l 3).symm
  have m : ground (8+t%13) 4=x (-4) := (l 4).symm
  dsimp only at e
  rw [a,b,c,d,m] at e
  exact ⟨e.1,e.2.1,e.2.2,Sound.silent h⟩

theorem Ready.marked (h : Ready x) : contact x=true := (shape (t:=0) h.lower).enter

theorem command (p : Lower x 0 11) : Report (Rule30.step x) (x 1) := by
  cases q : x 1 with
  | false =>
    have a := p.next (fun g=>Bool.false_ne_true (q.symm.trans g.2))
    have u := shape (t:=4) a
    exact ⟨u.enter,u.due,a.current,iff_of_false u.silent Bool.false_ne_true⟩
  | true =>
    have g := (Canal.atZero x).mpr ⟨p.current,q⟩
    have e := (Sound.inverted p g).2
    have a : Rule30.step x (-4)=true := e 3
    have b : Rule30.step x (-3)=false := e 2
    have c : Rule30.step x (-2)=false := e 1
    have d : Rule30.step x (-1)=true := e 0
    exact ⟨by simp [contact,b],by simp [gate,a,b,c,d],(Sound.inverted p g).1,
      iff_of_true ((Sound.alarmBit_iff _).mpr (Sound.disturbed p g rfl)) rfl⟩

theorem Ready.report (h : Ready x) : Report (run x 4) (read x) := by
  rw [←h.output]
  exact command (reach h.lower h.front).2

theorem Ready.early (h : Ready x) (l : t<4) : Rhythm (run x t) t := by
  have u := reach h.lower h.front
  by_cases m : t<3
  · exact shape (u.1 _ m).1
  rw [show t=3 by omega]
  exact shape u.2

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
