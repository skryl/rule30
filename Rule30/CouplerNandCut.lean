import Rule30.CouplerNandBridge

/-! A single fixed veto site blocks all three active inputs.
The quiet input already has zero there. No exterior assumptions. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Nand

def cut (x : Row) (d : Int) : Row := fun i => if i=d+8 then false else x i

theorem cut_at (x : Row) (d : Int) :
    cut x d (d+8)=false ∧ ∀ i≠d+8, cut x d i=x i := by
  exact ⟨if_pos rfl,fun _ k => if_neg k⟩

private def entry : Stage := ⟨6,0x1c,[20,60]⟩
private def stop : Stage := ⟨5,7,[13,45]⟩

private theorem valid : silence 45 entry [stop]=true := by decide +kernel

variable {x : Row} {d : Int}

private theorem accepted {p : Bool} (h : Has x (d+1) 12 (port p)) :
    entry.holds (cut x d) d := by
  let v := if p then 20 else 60
  have e : ∀ (p : Bool) (i : Fin 12),
      (entry.val (if p then 20 else 60)).testBit i.val=
        (if i.val=7 then false else (port p).testBit i.val) := by decide +kernel
  refine ⟨v,by unfold v; cases p <;> decide,fun i l => ?_⟩
  have u : i<12 := l
  rw [e p ⟨i,u⟩,cut]
  by_cases s : i=7
  · rw [if_pos s,if_pos (by omega)]
  rw [if_neg s,if_neg (by omega)]
  exact h _ u

theorem Wire.cutoff (g : Wire x d) :
    let y := cut (run x 41) d
    Lower y d 45 ∧ Off y d ∧ Locked (step y) d 46 := by
  have z := g.bridge
  have l : Lower (cut (run x 41) d) d 45 := by
    intro i
    rw [(cut_at _ _).2 _ (by omega),z.1]
  exact ⟨l,closed l (accepted z.2) valid⟩

variable {near a b : Bool}

theorem Gate.veto (g : Gate x d near a b) :
    let y := cut (run x 43) d
    run x 43 (d+8)=(!(a && b)) ∧ Lower y d 45 ∧ Off y d ∧ Locked (step y) d 46 := by
  rw [show 43=2+41 by decide,run_add]
  exact ⟨g.compute.1.carrier.trans g.compute.2,g.compute.1.cutoff⟩

end Nand
end Rule30.Coupler
