import Rule30.CopperGuardDuetStation

/-!
Single-site interventions at the launch, then at the crossing.
All edits are diagnostics and absent from the installed evolution.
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

open Frontier.Trace (edit)

def view (z : Nat → Row) (t : Nat) : Row := fun i => z t (b.point t i)
def changeAt (t : Nat) := edit (b.row) t (b.point t (b.pin))
def before (w : Word) := b.changeAt (b.tick w)
def veto := b.changeAt (b.visit)

theorem follows (t u : Nat) : b.changeAt t (t+u)=run (b.changeAt t t) u := by
  simp only [changeAt,edit,if_neg (show ¬t+u<t by omega),
    Nat.lt_irrefl,if_false,Nat.add_sub_cancel_left,Nat.sub_self,run]

private theorem lifted (a : Int) {z : Nat → Row} {t : Nat}
    (h : ∀ u, z (t+u)=run (z t) u) (u : Nat) :
    (fun i => z (t+u) (i+↑(t+u)-a))=
      frame (fun i => z t (i+↑t-a)) u := by
  funext i
  have q : (fun j => z t (j+↑t-a))=Copper.place (z t) (↑t-a) := by
    funext j;dsimp only [Copper.place]
    congr 1;omega
  rw [q,frame,Copper.translate,h]
  congr 1;omega

theorem flow {z : Nat → Row} {t : Nat}
    (h : ∀ u, z (t+u)=run (z t) u) (u : Nat) :
    b.view z (t+u)=frame (b.view z t) u := lifted _ h u

theorem changed (t : Nat) (j : Int) :
    b.view (b.changeAt t) t j=
    if j=b.pin then !(frame (b.line) t j) else frame (b.line) t j := by
  rw [view,changeAt,edit,if_neg (by omega),Nat.sub_self,run]
  by_cases e : j=b.pin
  · rw [e,if_pos rfl,CyclicScan.Duet.change.bit,Bool.xor_true,physical]
  rw [if_neg e,CyclicScan.Duet.change.other _ _ _ (by unfold point;omega),physical]

theorem displaced (t u : Nat) (l : t≤u) :
    Rightmost (b.view (b.changeAt t) u) (frame (b.line) u) (b.pin) := by
  rw [show u=t+(u-t) by omega,flow _ (b.follows t),Ruler.add]
  apply Ruler.front
  constructor
  · rw [changed,if_pos rfl];simp
  intro i g
  rw [changed,if_neg (by omega)]

namespace Matches
variable {b} {w : Word} (g : b.Matches w)
include g

theorem chain :
    run b.row (b.tick w) (b.point (b.tick w) b.pin)=b.bad ∧
    run b.row b.visit (b.point b.visit b.pin)=b.bad ∧
    b.before w b.visit (b.point b.visit b.pin)=(!b.bad) := by
  have l := g.follow
  unfold opening at l
  have d := Bool.eq_not_of_ne (b.displaced (b.tick w) b.visit (by unfold visit;omega)).1
  rw [crossing] at d
  rw [physical,physical,g.head,crossing]
  exact ⟨rfl,rfl,d⟩

theorem erased (m j : Nat) (v : Word) :
    ¬parse (b.clock w) m (b.view (b.before w) (b.tick w)) j (b.target::v)=true := by
  obtain ⟨u,f⟩ := g.front
  have d := (Queue.Binary.reaches (b.initialAge w) (g.activeTo b.index (by omega))).2.1
  change (b.clock w).E+b.stamp w _=age _ (b.tape w) at d
  rw [f] at d
  apply Queue.Binary.noHead d
  rw [tap_eq,←projection,g.launch]
  exact b.displaced _ _ (Nat.le_refl _)

end Matches

end Rule30.Copper.GuardDuet.Board
