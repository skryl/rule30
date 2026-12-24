import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismSpan

/-!
An explicit finite address and the exact halt bit. No simultaneous reads across arms are necessary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

def number : Mode → Nat
  | .gate h => h.val
  | .wait k => 19+k.val
  | .back => 38
  | .hear r => 39+r.val

theorem count (u : Mode) : number u<45 := by
  cases u <;> dsimp only [number] <;> omega

theorem distinct {u v : Mode} (e : number u=number v) : u=v := by
  cases u <;> cases v <;> dsimp only [number] at e <;> first
    | rfl
    | omega
    | congr 1;ext;omega

def address (q : Control) : Fin 1110870 :=
  ⟨24686*number q.mode+q.phase.val,by have := count q.mode; have := q.phase.isLt;omega⟩

theorem finiteControl {q v : Control} (e : address q=address v) : q=v := by
  cases q with
  | mk u p =>
    cases v with
    | mk w k =>
      have h := congrArg Fin.val e
      dsimp only [address] at h
      have y := p.isLt
      have t := k.isLt
      have z := distinct (by omega : number u=number w)
      have p' : p=k := Fin.ext (by omega)
      rw [z,p']

theorem singles (x : Row) (s : State) :
    (s.ctrl.mode=.back ∧ sense x s=(tap x s.atPoint.other,false)) ∨
    (∃h,s.ctrl.mode=.gate h ∧ sense x s=GuardRun.guard x s.atPoint.primary) ∨
    (sense x s=(tap x s.atPoint.primary,false)) := by
  cases e : s.ctrl.mode with
  | gate h => exact .inr (.inl ⟨h,rfl,by simp [sense,e]⟩)
  | back => exact .inl ⟨rfl,by simp [sense,e]⟩
  | wait k => exact .inr (.inr (by simp [sense,e]))
  | hear k => exact .inr (.inr (by simp [sense,e]))

theorem stopsOn (x : Row) (d : Nat) (s : State) :
    step x d s=none ↔ (∃h,s.ctrl.mode=.gate h) ∧ tap x s.atPoint.primary=false := by
  cases e : s.ctrl.mode with
  | gate h =>
    cases a : tap x s.atPoint.primary <;> simp [step,decision,sense,select,GuardRun.guard,e,a]
    split <;> simp
  | back =>
    cases a : tap x s.atPoint.other <;> simp [step,decision,sense,select,e,a]
  | wait k =>
    cases a : tap x s.atPoint.primary <;> simp [step,decision,sense,select,e,a]
    split <;> simp
  | hear k =>
    cases a : tap x s.atPoint.primary <;> simp [step,decision,sense,select,e,a]

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
