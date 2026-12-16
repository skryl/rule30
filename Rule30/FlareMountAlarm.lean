import Rule30.FlareMountCode

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Mill (point base Station)

variable (p : Program) {q : Program} {w : Word}

theorem station (h : persistent q w=false) :
    Station (board p q w) (limit p q w.length) := by
  have z := passable ((invariant p q w).trans h)
  intro a l
  rw [lower _ _ _ _ (by
    rw [current,extended];unfold endAt last point;unfold limit at l;omega)]
  rw [extended] at z
  exact z _ l

theorem hush (h : persistent q w=true) :
    Mill.Socket.Quiet (Mill.trace (board p q w) 2) ∧ ¬rings (board p q w) := by
  obtain ⟨i,b,c⟩ := earliest ((invariant p q w).trans h)
  have e := west q b.1
  have y := location i
  have r (a : Int) (l : a≤gate (tag i)+7) :
      board p q w a=row q (pad p q w) a :=
    lower _ _ _ _ (by rw [current];unfold endAt;omega)
  have z := cap b c
  have m : Socket (board p q w) (tag i) := by
    constructor
    · intro j l
      rw [r j (by omega)]
      exact (block b c).1.1 j l
    have g : Packet.Has (board p q w) (gate (tag i)) 7 176 := by
      intro j l
      rw [r _ (by omega)]
      exact z j (by omega)
    rw [Cut.packedWord g]
  have u : board p q w (terminal (tag i))=true := by
    rw [r _ (by unfold terminal;omega)]
    exact (block b c).2
  refine ⟨?_,m.silent u⟩
  intro t
  rw [Mill.trace,(m.protected u t).1 2 (by unfold gate;omega),Mill.Socket.clock]
  exact same (by unfold gate tag;omega)

theorem pairIff (w : Word) (l : Aligned q) :
    (∃ t,Mill.double (Mill.trace ((code p q).row w) 2) t) ↔ Halts next halted (initial q w) := by
  rw [encoded,classification l]
  cases z : persistent q w
  · exact iff_of_true ⟨_,(station p z).pair.1⟩ rfl
  exact iff_of_false (fun ⟨t,a⟩ => (hush p z).1.absent t a) (by decide)

def date (p q : Program) (w : Word) := Mill.event (limit p q w.length)+1

theorem lamp (z : persistent q w=false) :
    Mill.First (fun t => Prefix.alarm.fires (run (board p q w) t)) (date p q w) := by
  have a := (station p z).alarm
  exact ⟨(Prefix.fires _).mpr a.1,fun i l u => a.2 i l ((Prefix.fires _).mp u)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
