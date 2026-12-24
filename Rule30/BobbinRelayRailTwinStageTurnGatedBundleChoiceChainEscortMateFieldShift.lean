import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldEdge
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldVisit

/-! An autonomous radius-one comparison medium with two independent tracks.
Only the initial position and phase of a single boundary encode the input. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev Cell := Paint × Shade
abbrev Line := Int → Cell

def weave (M : Machine) (a t : Nat) (x : Int) : Cell :=
  (texture M (408+(t : Int)-x).toNat,shade a t x)

def localRule (west center east : Cell) : Cell := (west.1,roll center.2 east.2)

def evolve (u : Line) : Nat → Line
  | 0 => u
  | n+1 => fun x => localRule (evolve u n (x-1)) (evolve u n x) (evolve u n (x+1))

def shows : Shade → Bool
  | .inside => true
  | _ => false

def bit (c : Cell) : Bool := lit c.1 (shows c.2)

theorem evolution (M : Machine) (a t : Nat) (x : Int) :
    evolve (weave M a 0) t x = weave M a t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [evolve,ih,localRule,weave,shadeStep]
    rw [show 408+((t+1:Nat):Int)-x = 408+(t:Int)-(x-1) by omega]

def site (p : Point) : Int := 408+(p.1 : Int)-p.2
def look (u : Line) (p : Point) := bit (evolve u p.1 (site p))

theorem isInside (w x : Int) (r : Phase) :
    shows (surface w r x) = true ↔ x<w := by
  unfold surface
  split
  · exact iff_of_true rfl ‹_›
  · split <;> simp_all [shows]

theorem light (a : Nat) (p : Point) :
    shows (shade a p.1 (site p)) = before a p := by
  rw [Bool.eq_iff_iff,shade,isInside,boundary]
  rfl

theorem observed (M : Machine) (a : Nat) (p : Point) :
    look (weave M a 0) p=read M a p := by
  rw [look,evolution]
  have w : (408+(p.1 : Int)-site p).toNat=p.2 := by unfold site;omega
  dsimp only [bit,weave]
  rw [w,light]
  rfl

theorem exterior (M : Machine) (a : Nat) :
    (∀x : Int, x<edge a 0 → x≤408 →
      weave M a 0 (x-↑(543348*period M.d : Nat))=weave M a 0 x) ∧
    (∀x : Int, edge a 0<x → 408<x → weave M a 0 x=(.plain false,.outside)) := by
  constructor
  · intro x e h
    have k : x-↑(543348*period M.d : Nat)<edge a 0 := by omega
    have w : (408+(↑(0:Nat):Int)-(x-↑(543348*period M.d : Nat))).toNat=
        (408+(↑(0:Nat):Int)-x).toNat+543348*period M.d := by omega
    simp only [weave,w,stripe,shade,surface,if_pos k,if_pos e]
  · intro x e h
    have k : (408+(↑(0:Nat):Int)-x).toNat=0 := by omega
    have u : ¬x<edge a 0 := by omega
    have w : x≠edge a 0 := by omega
    simp only [weave,k,shade,surface,if_neg u,if_neg w]
    rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
