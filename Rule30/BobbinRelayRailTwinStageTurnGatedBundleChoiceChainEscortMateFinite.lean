import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateLocal

/-!
A four-bit mode per arm and an input-independent bound on elapsed ticks between decisions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

def slot (k : Nat) : Fin 5 := ⟨k%5,Nat.mod_lt _ (by decide)⟩

theorem valSlot {k : Nat} (e : k<5) : (slot k).val=k := Nat.mod_eq_of_lt e

def codeMode : Mode → Fin 16
  | .scan => 0
  | .read i => ⟨i.val+1,by omega⟩
  | .wait i => ⟨i.val+6,by omega⟩
  | .send i => ⟨i.val+11,by omega⟩

theorem finite {u v : Mode} (a : codeMode u=codeMode v) : u=v := by
  have y := congrArg Fin.val a
  cases u <;> cases v <;> dsimp only [codeMode] at y
  all_goals first | rfl | omega | (congr 1;omega)

theorem upper (f : Fin 5 → Nat) : ∃k,∀i,f i≤k := by
  suffices h : ∀n,∃k,∀i,i.val<n → f i≤k by
    obtain ⟨k,a⟩ := h 5
    exact ⟨k,fun i => a i i.isLt⟩
  intro n
  induction n with
  | zero => exact ⟨0,by intros;omega⟩
  | succ n ih =>
    obtain ⟨k,a⟩ := ih
    refine ⟨k+f (slot n),?_⟩
    intro i b
    by_cases v : i.val<n
    · exact Nat.le_trans (a i v) (Nat.le_add_right ..)
    have z : i=slot n := Fin.ext (by rw [valSlot (by omega)];omega)
    rw [z];omega

theorem maxMode (f : Mode → Nat) : ∃k,∀i,f i≤k := by
  obtain ⟨m,a⟩ := upper (fun i => f (.read i))
  obtain ⟨n,b⟩ := upper (fun i => f (.wait i))
  obtain ⟨r,c⟩ := upper (fun i => f (.send i))
  refine ⟨f .scan+m+n+r,?_⟩
  intro u;cases u
  · omega
  · rename_i i;have := a i;omega
  · rename_i i;have := b i;omega
  rename_i i;have := c i;omega

theorem bound (d : Nat) :
    ∃k,leave.1≤k ∧ ∀s b i,(table d s b i).2.1≤k := by
  let f (s b : Bool) (i : Mode) := (table d s b i).2.1
  obtain ⟨n,a⟩ := maxMode (fun i => f false false i+f false true i+
    f true false i+f true true i)
  refine ⟨leave.1+n,Nat.le_add_right ..,?_⟩
  intro s b i
  have := a i
  dsimp only [f] at this
  cases s <;> cases b <;> omega

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
