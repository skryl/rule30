import Rule30.TrackSpoolQuotientDelayTrailSource
import Rule30.LampStopOctaveRankRoutedEdit

/-!
An extended western panel holds two independent operands ahead of
the protected suffix. Use a single weighted field for each. The
rank produced by the first three commands can reach both operands.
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

namespace Branch

def layout : Format := ⟨⟨29,Routed.plate⟩,2611,24⟩
def data (a b c d v : Bool) (w : Word) : Code :=
  (1024,false)::(1,!a)::(1356,!b)::(282,!c)::(1536,!d)::(1024,!v)::layout.slots 0 w
def precision (n : Nat) := layout.level n
def board (a b c d v : Bool) (w : Word) := layout.panel.board (data a b c d v w) (precision w.length)
def date (a b c d v : Bool) (w : Word) := Spread.time (data a b c d v w) (precision w.length)
def contact (a b c d v : Bool) (w : Word) := frame (board a b c d v w) (date a b c d v w)

variable (a b c d v : Bool) (w : Word)

theorem fixed :
    (data a b c d v w).map Prod.fst=1024::1::1356::282::1536::1024::layout.weights 0 w.length ∧
    (data a b c d v w).map Prod.snd=false::(a::b::c::d::v::w).map Bool.not := by
  obtain ⟨g,h,_⟩ := layout.active 0 w
  simp [data,g,h]

theorem charged :
    Pace.Halve.value (data a b c d v w)=a.toNat+2*(Routed.index b c d v+layout.pack 0 w) := by
  have t := (layout.active 0 w).2.2
  have h := fit (layout.slots 0 w)
  unfold Pace.Halve.value at t
  unfold data Pace.Halve.value Routed.index Next.index Rank.slots
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> simp [bound,sum] <;> omega

theorem small (b c d v : Bool) : Routed.index b c d v≤layout.limit := by
  cases b <;> cases c <;> cases d <;> cases v <;> decide

theorem earliest :
    Spread.mark (contact a b c d v w) 0 ∧
    ∀t<date a b c d v w,¬Spread.mark (frame (board a b c d v w) t) 0 :=
  layout.panel.first _ _

theorem finite :
    ∃r,(∀i,i< -30 → board a b c d v w i=false) ∧ ∀i,r≤i → board a b c d v w i=false :=
  ⟨_,layout.panel.finite _ _⟩

theorem gate :
    let y := contact a b c d v w
    layout.Track y 0 (Routed.index b c d v) w ∧ Head y a b c ∧ Blank y ∧
    Routed.Run y a b c d v ∧ Routed.Effects (frame y 19) a b c d v ∧
    ∀e,Routed.Run (put y 8 e) e b c d v ∧ Routed.Effects (frame (put y 8 e) 19) e b c d v := by
  obtain ⟨s,z,h,r,j,t,p⟩ := layout.enter _ 10 _ a w (small b c d v) (by decide) (charged a b c d v w)
  refine ⟨s,?_⟩
  unfold contact board date precision
  rw [t] at h r ⊢
  obtain ⟨g,l,n,u⟩ := Routed.handoff z h r p
  obtain ⟨f,k⟩ := Routed.causal z h r p
  exact ⟨g,l,n,f,fun e => ⟨u e,k e⟩⟩

theorem safe :
    ∀t≤24,layout.Keeps (frame (contact a b c d v w) t) 0 w :=
  fun t l => layout.visible (m:=Routed.index b c d v)
    (by rw [Format.cap];exact Nat.lt_succ_of_le (small b c d v)) t l (gate a b c d v w).1

end Branch
end Rule30.TrackSpool.Quotient.Delay.Trail
