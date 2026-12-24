import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismControl

/-!
Updates use fixed displacements of two synchronously moving sensors.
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

/-- Finite memory. A phase is the carry in the rounded reflection. -/
structure Control where
  mode : Mode
  phase : Fin 24686

/-- Time and positions are part of the orbit geometry. -/
structure Cursor where
  tick : Nat
  left : Nat
  right : Nat

structure State where
  ctrl : Control
  atPoint : Cursor

def Cursor.primary (p : Cursor) : Point := (p.tick,p.left)
def Cursor.other (p : Cursor) : Point := (p.tick,p.right)
def Cursor.add (p q : Cursor) : Cursor := ⟨p.tick+q.tick,p.left+q.left,p.right+q.right⟩

def startState : State := ⟨⟨.gate 0,24685⟩,⟨31665,46413,0⟩⟩

def sense (x : Row) (s : State) : Bool × Bool :=
  match s.ctrl.mode with
  | .gate _ => GuardRun.guard x s.atPoint.primary
  | .back => (tap x s.atPoint.other,false)
  | _ => (tap x s.atPoint.primary,false)

def advance (q : Control) (m : Move) :=
  q.phase.val+(2*m.t-24685*m.r)

def update (q : Control) (m : Move) : Control :=
  ⟨m.out,⟨advance q m%24686,Nat.mod_lt _ (by decide)⟩⟩

def displacement (q : Control) (m : Move) : Cursor :=
  ⟨15*m.t+m.out.offset.1-q.mode.offset.1,
   543348*m.r+m.out.offset.2-q.mode.offset.2,543348*(advance q m/24686)⟩

/-- The finite lookup never receives either position or a tick count. -/
def decision (d : Nat) (q : Control) (b : Bool × Bool) : Option (Control × Cursor) :=
  (select d b.1 b.2 q.mode).map (fun m => (update q m,displacement q m))

def step (x : Row) (d : Nat) (s : State) : Option State :=
  (decision d s.ctrl (sense x s)).map (fun z => ⟨z.1,s.atPoint.add z.2⟩)

inductive Route (x : Row) (d : Nat) : State → State → Prop
  | one {s s'} : step x d s=some s' → Route x d s s'
  | thenGo {s s' t} : Route x d s s' → Route x d s' t → Route x d s t

inductive Ends (x : Row) (d : Nat) : Nat → State → Prop
  | halt {s} : step x d s=none → Ends x d 0 s
  | go {s s' n} : step x d s=some s' → Ends x d n s' → Ends x d (n+1) s

def stops (x : Row) (d : Nat) (s : State) := ∃n,Ends x d n s

variable {x : Row} {d n : Nat} {s t : State}

theorem Route.follow (e : Route x d s t) (a : stops x d t) : stops x d s := by
  induction e with
  | one h => obtain ⟨n,y⟩ := a;exact ⟨n+1,.go h y⟩
  | thenGo _ _ ih it => exact ih (it a)

theorem Route.earlier (e : Route x d s t) (a : Ends x d n s) : ∃k<n,Ends x d k t := by
  induction e generalizing n with
  | one h =>
    cases a with
    | halt r => rw [h] at r;contradiction
    | go r y => rw [h] at r;cases r;exact ⟨_,Nat.lt_succ_self _,y⟩
  | thenGo _ _ ih it =>
    obtain ⟨k,v,t⟩ := ih a
    obtain ⟨r,b,z⟩ := it t
    exact ⟨r,Nat.lt_trans b v,z⟩

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
