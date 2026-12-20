import Rule30.GridRevisitClockRailParityCrossLoop
import Rule30.BobbinRelayRailTwinStageSignalCycle

/-!
One live rear contact selects a conditional addition to a fresh
base m. The full output pair, with its exact end marker, can run
arbitrary subsequent register instructions. This reload consumes
the two old counts. Commands alone determine its cost and width.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Select

def trim (k m : Nat) := 22*k+10+29*m
def cost (k m : Nat) := 15*trim k m-12
def block (k m : Nat) (s : Tape) :=
  Signal.feed false k m (fillTrace (Flip.Reset.pulses (trim k m)) s)
def head (k m : Nat) := Turn.front false k m+trim k m
def result (k m : Nat) (v : Bool) := m+Signal.choose v k

variable {x s : Tape} {n k m i j : Nat}

theorem bounds (k m : Nat) : 1<cost k m ∧ cost k m<Signal.span k m := by
  unfold cost trim Signal.span Zero.span;omega

theorem incoming (h : Joint x n (i+1) j false) : At x n (Short.line j) := by
  have q := Zero.trim h.rear
  rw [Flip.common] at q
  exact (At.take q).1

theorem generation (h : Joint x n (i+1) j false) (d : drop x n=block k m s) :
    scan x n=(j != 0) := (Signal.tap (incoming h) d).1

theorem write (h : Joint x n (i+1) j false) (d : drop x n=block k m s) (v : Bool) :
    let y := replace (scan x) n v
    Joint (passes y (cost k m-1)) (n+Signal.span k m) (head k m) (result k m v) false ∧
    drop (passes y (cost k m-1)) (n+Signal.span k m)=s := by
  let y := replace (scan x) n v
  obtain ⟨r,e⟩ := Signal.redirect (incoming h) d v
  have a : Turn.back (!v) k m=result k m v+trim k m := by
    cases v <;> simp [Turn.back,Stage.rate,result,trim,Signal.choose] <;> omega
  have p := Opposed.move r (r:=trim k m) (by rw [a];omega)
  have t := Zero.trim r.backward
  rw [a,Flip.Reset.includePulses] at t
  have u := (At.take t).1
  unfold At at u
  rw [Flip.Reset.lengths] at u
  have f := Profile.restore _ u e
  have g : 15*trim k m=13+(cost k m-1) := by unfold cost trim;omega
  rw [a,Nat.add_sub_cancel,g,passes_add,reverse_cancel] at p
  rw [g,passes_add,reverse_cancel] at f
  exact ⟨p,f⟩

theorem active (h : Joint x n (i+1) j false) (d : drop x n=block k m s) :
    Joint (passes x (cost k m)) (n+Signal.span k m) (head k m)
      (if j=0 then m+k else m) false ∧
    drop (passes x (cost k m)) (n+Signal.span k m)=s := by
  have u := write h d (j != 0)
  dsimp only at u
  have z : result k m (j != 0)=(if j=0 then m+k else m) := by
    by_cases p : j=0
    · subst j;rfl
    rw [bne_iff_ne.mpr p,if_neg p];rfl
  rw [Signal.unchanged (incoming h) d,z] at u
  rw [show passes x (cost k m)=passes (scan x) (cost k m-1) by
    have a : passes x (1+(cost k m-1))=passes (scan x) (cost k m-1) :=
      passes_add _ _ _
    rw [show 1+(cost k m-1)=cost k m by have := bounds k m;omega] at a;exact a]
  exact u

end Select

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
