import Rule30.LampStopOctaveRankCold

/-!
A compact 68-step table suffices for any finite continuation of
the divider. The table may span arbitrarily many laps.
-/
namespace Rule30.LampStop.Octave.Rank
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open Half (clock)
open Half.Band (Layer Idle)
open Ruler (frame)

structure Table where
  width : Nat
  positive : 2≤width
  bank : Nat → Nat
  bounded : ∀i,bank i<2^width
  update : ∀k,Layer clock width (bank k) 68=bank (k+1)

namespace Table
variable (s : Table)

def stage (t : Nat) := Layer clock s.width (s.bank (t/68)) (t%68)
def edge (t : Nat) := eff (s.stage t)

theorem bound (t : Nat) : s.stage t<2^s.width := by
  unfold stage
  cases t%68 with
  | zero => rw [Layer];exact s.bounded _
  | succ i => rw [Layer];exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stable (t : Nat) : s.stage t<2^s.width ∧ eff (s.stage t)=s.edge t ∧
    ∀q : Fin 4,eff q.val=clock t →
      tick (2^s.width*q.val+s.stage t)%2^s.width=s.stage (t+1) := by
  refine ⟨s.bound t,rfl,?_⟩
  intro q e
  rw [effective (s.bound t) q,e,show clock t=clock (t%68) by simp [clock],stage,←Layer,stage]
  by_cases h : t%68=67
  · rw [h,show (t+1)%68=0 by omega,show (t+1)/68=t/68+1 by omega]
    exact s.update (t/68)
  rw [show (t+1)/68=t/68 by omega,show (t+1)%68=t%68+1 by omega]

theorem installed {x : Row} {j : Int} {t : Nat}
    (z : Strip x (j-↑s.width) s.width (s.bank 0)) (h : Idle clock x j t) :
    Strip (frame x t) (j-↑s.width) s.width (s.stage t) ∧ Idle s.edge x (j-↑s.width) t :=
  Half.Band.idle s.positive s.stable z h

end Table
end Rule30.LampStop.Octave.Rank
