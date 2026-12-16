import Rule30.ForwardLoomBraidBell110LatchCrossing

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
variable {x : Row} {b : Bool} {t : Nat}

theorem Live.quiet (h : Live x (Latch.label b)) (u : t<period) : ¬mark x t := by
  unfold period at u
  by_cases c : t<9162
  · have a := Prime.early h.atStation (endsPanel _) (d:=true) h.hears c
    simp [a]
  intro q
  apply absent t u
  intro i
  rw [h.finish (by omega) (by omega)]
  exact q i

theorem Live.early (h : Live x .ring) (l : t<9162) : mark x t ↔ t=1321 := by
  have v : Heard x false := by
    intro u r
    have a := extended (active x) u (-60-↑u) (by omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,h.atStation.full.beat] at a
    rw [active,view_run,←run_add,view] at a
    exact a
  simp [Prime.early h.atStation (endsPanel _) v l]

theorem Live.shows (h : Live x .ring) :
    Cert.detector.fires (run x 1321) := by
  have a : Holly.Home.Trigger (extension (active x)) 0 := h.atStation.full
  have r0 := a.raw.after 316 (m:=363) (by decide)
  rw [Cert.fires]
  intro i l
  have r := r0 (344+i) (by omega)
  rw [show (-732:Int)+↑(316:Nat)+↑(344+i:Nat)= -72+↑i by omega] at r
  have p := extended (active x) 316 (-388+↑i) (by omega)
  rw [Ruler.frame,Ruler.frame,show (-388:Int)+↑i+↑(316:Nat)= -72+↑i by omega,
    active,view_run,←run_add,view,show (-818:Int)+(-72+↑i)= -890+↑i by omega] at p
  exact (Cert.seen ⟨i,l⟩).symm.trans (r.trans p.symm)

theorem Live.asleep (h : Live x .sleep) (k : Nat) : Live (run x (period*k)) .sleep := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next (b:=true)

theorem Live.hushed (h : Live x .sleep) (t : Nat) : ¬mark x t ∧ ¬alarm x t := by
  have q := (h.asleep (t/period)).quiet (b:=true) (t:=t%period) (Nat.mod_lt _ (by decide))
  rw [←East.split,Nat.div_add_mod] at q
  exact ⟨q,fun a => q (Cert.implies a)⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
