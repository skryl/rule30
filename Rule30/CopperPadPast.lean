import Rule30.CopperPadPlate

/-! Exclude the nine-site station word throughout the entire
prehistory, with a finite calculation for the final 36 rows. The
receiver never needs the launch date. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def seed (b : Bool) := if b then 0xef937875b else 0xe2291ef88

private theorem traceEnd (b : Bool) : Ray.walk (seed b) 35=cells b := by
  cases b <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem traceSafe : ∀ b : Bool, ∀ t : Fin 36, ¬∀ i : Fin 9,
    (Ray.walk (seed b) t.val).testBit (35-t.val+i.val)=(0x1b6:Nat).testBit i.val := by
  decide +kernel

variable {x : Row} {T : Nat} {b : Bool}

theorem early (h : ∀ i>(35:Int)-↑T, x i=false) (a : Top (run x T) 0 (cells b))
    (e : 35≤T) (u : Nat) (l : u≤T) : ¬alarm (run x u) := by
  intro v
  by_cases f : u<T-35
  · have z : run x u 1=false := by
      have q : ∀ j≥(1:Int)-↑u,x j=Edge.blank j := fun _ k => h _ (by omega)
      have k := Ruler.same q u (1-↑u) (Int.le_refl _)
      rw [frame,Int.sub_add_cancel,frame,Int.sub_add_cancel] at k
      rw [k]
      have g : ∀ j, run Edge.blank j=Edge.blank := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [run,ih];rfl
      rw [g];rfl
    exact Bool.false_ne_true (z.symm.trans (alarmHit v).2)
  have r : Top (frame (run x (T-35)) 35) (-35) (Ray.walk (seed b) 35) := by
    intro i
    rw [traceEnd,frame,show (-35:Int)+↑i+↑(35:Nat)=0+↑i by omega]
    rw [←run_add,Nat.sub_add_cancel e,a]
  have t := Edge.recoverTop ((show Edge.Finite x from ⟨_,h⟩).run _) r
  let d := u-(T-35)
  apply traceSafe b ⟨d,by unfold d;omega⟩
  intro i
  have c := t.run d (35-d+i.val)
  rw [frame,show (-35:Int)+↑(35-d+i.val:Nat)+↑d=0+↑i.val by unfold d;omega] at c
  rw [←run_add,show T-35+d=u by unfold d;omega] at c
  exact c.symm.trans (v _ i.isLt).symm

end Rule30.Copper.Pad
