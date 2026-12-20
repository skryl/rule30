import Rule30.TrackSpoolQuotientDelayTrailBoard
import Rule30.TrackSpoolQuotientDelayTrailKeep
import Rule30.TrackSpoolQuotientDelaySpreadInput
import Rule30.LampStopOctaveRankNext

/-!
A single binary choice per source letter. The four small weights
send three independent append requests and a fourth free letter
through the western panel. All remaining weights supply the serial
track. The alignment and lengths are independent of the letters.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Format
variable (f : Format)

def slots (i : Nat) : Word → Code
  | [] => []
  | b::w => (2*f.weight i,!b)::slots (i+1) w

def weights (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (2*f.weight i)::weights (i+1) n

theorem active (i : Nat) (w : Word) :
    (f.slots i w).map Prod.fst=f.weights i w.length ∧
    (f.slots i w).map Prod.snd=w.map Bool.not ∧
    Pace.Halve.value (f.slots i w)=2*f.pack i w := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨g,h,u⟩ := ih (i+1)
    have t := fit (f.slots (i+1) w)
    unfold Pace.Halve.value at u ⊢
    rw [slots,List.map_cons,List.map_cons,List.map_cons,List.length_cons,weights,g,h,bound,
      sum,pack,charge]
    cases b <;> simp <;> omega

end Format

def scheme : Format := ⟨⟨21,LampStop.Octave.Rank.Next.seat⟩,563,20⟩
def depth (n : Nat) := scheme.level n
def data (a b c d : Bool) (w : Word) : Code :=
  (1,!a)::(332,!b)::(282,!c)::(512,!d)::scheme.slots 0 w
def source (a b c d : Bool) (w : Word) := scheme.panel.board (data a b c d w) (depth w.length)
def time (a b c d : Bool) (w : Word) := Spread.time (data a b c d w) (depth w.length)
def pulse (a b c d : Bool) (w : Word) := frame (source a b c d w) (time a b c d w)

variable (a b c d : Bool) (w : Word)

theorem fixed :
    (data a b c d w).map Prod.fst=1::332::282::512::scheme.weights 0 w.length ∧
    (data a b c d w).map Prod.snd=(a::b::c::d::w).map Bool.not := by
  obtain ⟨g,h,_⟩ := scheme.active 0 w
  simp [data,g,h]

theorem dimensions (e f g h : Bool) (r : Word) (l : w.length=r.length) :
    let v := Spread.align (data a b c d w) (depth w.length)
    let u := Spread.align (data e f g h r) (depth r.length)
    Pace.age v=Pace.age u ∧ Pace.top 164 v=Pace.top 164 u := by
  have t : (data a b c d w).map Prod.fst=(data e f g h r).map Prod.fst := by
    rw [(fixed _ _ _ _ _).1,(fixed _ _ _ _ _).1,l]
  dsimp only
  apply Spread.same
  rw [Spread.align,Spread.align,List.map_append,List.map_append,t,(Spread.same t).1,l]

theorem earliest :
    Spread.mark (pulse a b c d w) 0 ∧
    ∀t<time a b c d w,¬Spread.mark (frame (source a b c d w) t) 0 :=
  scheme.panel.first _ _

theorem finite :
    ∃r,(∀i,i< -22 → source a b c d w i=false) ∧ ∀i,r≤i → source a b c d w i=false :=
  ⟨_,scheme.panel.finite _ _⟩

theorem charged :
    Pace.Halve.value (data a b c d w)=a.toNat+2*(Next.index b c d+scheme.pack 0 w) := by
  have t := (scheme.active 0 w).2.2
  have h := fit (scheme.slots 0 w)
  unfold Pace.Halve.value at t
  unfold data Pace.Halve.value Next.index Rank.slots
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bound,sum] <;> omega

end Rule30.TrackSpool.Quotient.Delay.Trail
