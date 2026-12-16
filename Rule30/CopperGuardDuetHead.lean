import Rule30.CopperGuardDuetClock

/-!
The selected front is both a raw command tap before computation
and an incoming cell after computation. No decoded source head is
consulted when computing the location of either occurrence.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

def pin := (b.baseClock).tap (b.index+1)
def lag := Frontier.reach (b.pin)
def visit := b.release+b.lag

theorem west : b.pin<0 := by
  have g := b.strict (b.index+1)
  change b.pin+↑(b.index+1)<b.crown at g
  have := b.room
  unfold crown resolve at g
  omega

theorem difference :
    Rightmost (b.impact (b.half)) (b.signal) (b.pin) := by
  have g := Ruler.front (b.baseClock.change (b.index+1)) b.release
  rw [Clock.row,←Ruler.add,Nat.add_comm] at g
  exact g

private theorem bound {x y : Row} {a i : Int} (h : Rightmost x y a)
    (m : x i=true) (n : y i=false) : i≤a := by
  apply Int.le_of_not_gt
  intro g
  rw [h.2 i g,n] at m
  contradiction

theorem near : -2*↑(b.half)≤b.pin := by
  let s := Frontier.lead (b.bad)
  have l : 0≤s := by unfold s Frontier.lead;split <;> decide
  have p := b.enough
  have d := b.duration
  have r : b.cut≤s-2*↑(b.half) := by unfold cut;omega
  have a : b.signal (s-2*↑(b.half))=false := by
    rw [raw _ _ r]
    exact (b.frontHigh).1 _ (by unfold s;omega)
  have m : b.impact (b.half) (s-2*↑(b.half))=true := by
    rw [travel _ _ _ r]
    exact (Frontier.advance (b.frontHigh) (b.half)).1.2
  have z : -2*(↑(b.half) : Int)≤s-2*↑(b.half) := by omega
  exact Int.le_trans z (bound (b.difference) m a)

theorem bounds :
    0<b.lag ∧ b.lag≤b.half ∧ b.lag≤b.flight ∧
    -2*↑(b.lag)≤b.pin ∧ b.pin≤ -2*↑(b.lag)+1 := by
  have := b.near
  have := b.west
  have := b.duration
  unfold lag Frontier.reach
  omega

theorem neutral : b.signal (b.pin)=false := by
  rw [raw _ _ (by have := b.near;have := b.duration;unfold cut;omega),
    pulse,if_pos (b.west)]

theorem Matches.head {b : Board} {w : Word} (h : b.Matches w) : frame (b.line) (b.tick w) (b.pin)=b.bad := by
  obtain ⟨m,e⟩ := h.residue
  have z := (b.baseClock).stride (b.moment w) (b.index+1) (2*m+(b.bad).toNat)
  rw [Clock.row,Clock.row,show (b.baseClock).P=b.rate from rfl,Nat.mul_add,
      ←Nat.mul_assoc,←half,←tick,←e] at z
  change b.signal (b.pin)=(frame (b.line) (b.tick w) (b.pin) ^^ _) at z
  rw [neutral] at z
  cases u : b.bad <;> cases j : frame (b.line) (b.tick w) (b.pin) <;>
    simp [u,j,Nat.add_mod,Nat.mul_mod] at z ⊢

theorem crossing : frame (b.line) (b.visit) (b.pin)=b.bad := by
  obtain ⟨a,_,e,c,d⟩ := b.bounds
  exact b.levels _ a e _ c d

end Rule30.Copper.GuardDuet.Board
