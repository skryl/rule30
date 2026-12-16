import Rule30.CopperTwiceStart

/-! The detector has no start signal. The upper edge bounds the
possibly nonblank prehistory and an exact inverse check excludes
the detector word on that entire interval. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def earlier (b : Bool) (d : Nat) := Ray.walk (crest b) (38-d)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ b : Bool, ∀ d : Fin 39,
    Ray.walk (earlier b d.val) d.val=strip b>>>72 ∧
    ¬∀ i : Fin 9, (earlier b d.val).testBit (d.val+i.val)=(0x1b6:Nat).testBit i.val :=
  by decide +kernel

variable (n : Nat) (b : Bool)

theorem noEarly (u : Nat) (l : u≤date n) : ¬Pad.alarm (run (start n b) u) := by
  intro h
  have v := support n b
  by_cases f : date n-u≥39
  · have z : run (start n b) u 1=false := by
      have q : ∀ i≥(1:Int)-↑u,start n b i=Edge.blank i := fun _ k => v _ (by omega)
      have k := Ruler.same q u (1-↑u) (Int.le_refl _)
      rw [frame,Int.sub_add_cancel,frame,Int.sub_add_cancel] at k
      have g : ∀ j, run Edge.blank j=Edge.blank := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [run,ih];rfl
      rw [k,g];rfl
    exact Bool.false_ne_true (z.symm.trans (Pad.alarmHit h).2)
  let d := date n-u
  have r := checked b ⟨d,by unfold d;omega⟩
  have a : Top (frame (run (start n b) u) d) (-↑d) (Ray.walk (earlier b d) d) := by
    intro i
    rw [r.1,frame,show -(d:Int)+↑i+↑d= -72+↑(72+i:Nat) by omega,←run_add,
      show u+d=date n by unfold d;omega,aperture,Nat.testBit_shiftRight]
  have e := Edge.recoverTop ((show Edge.Finite (start n b) from ⟨_,v⟩).run u) a
  apply r.2
  intro i
  have c := e (d+i.val)
  rw [show -(d:Int)+↑(d+i.val:Nat)=0+↑i.val by omega] at c
  exact c.symm.trans (h _ i.isLt).symm

end Rule30.Copper.Twice
