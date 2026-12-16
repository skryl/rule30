import Rule30.CopperGuardDuetHead

/-! Exact parsing, moves and raw cell at the selected launch. -/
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

open Queue.Binary (State)
open Queue.Fast (shape)

def stamp (w : Word) := Queue.Binary.elapsed b.program w
def commandAt (w : Word) (i : Nat) := b.rate*(epoch w+b.stamp w i)

theorem initialAge (w : Word) : (b.clock w).E=age 0 w := rfl

theorem projection (w : Word) (i : Nat) : frame b.line (b.commandAt w i)=(b.clock w).row (b.stamp w i) :=
  (b.row_eq w _).symm

variable {b} {w : Word}
namespace Matches
variable (g : b.Matches w)
include g

theorem activeTo (i : Nat) (h : i≤b.index+1) : live b.program w i :=
  fun j r => g.active j (Nat.lt_of_lt_of_le r h)

theorem command (i : Nat) (h : i≤b.index) :
    let c := b.clock w
    let t := b.stamp w i
    let s := b.current w i
    State c s t ∧ parse c (Queue.Fast.raw b.program).length (c.row t) i s.tape=true ∧
    ∃ d, 0<d ∧ (∀r, Move c (shape b.program) (c.row t) r ↔ r=d) ∧
      t+d=b.stamp w (i+1) ∧ State c (CTS.next s) (t+d) :=
  Queue.Binary.move (b.table w) (b.initialAge w) (g.activeTo (i+1) (by omega))

theorem unique (i j : Nat) (v : Word) (h : i≤b.index+1) :
    parse (b.clock w) (Queue.Fast.raw b.program).length (frame b.line (b.commandAt w i)) j v=
      true ↔ i=j ∧ v=(b.current w i).tape := by
  obtain ⟨_,u,z⟩ := Queue.Binary.reaches (b.initialAge w) (g.activeTo i h)
  rw [projection]
  exact Queue.Binary.parsed _ u z j v

theorem ordered (i j : Nat) (l : i<j) (h : j≤b.index+1) : b.commandAt w i<b.commandAt w j :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Queue.Binary.earlier (b.table w) (b.initialAge w) (g.activeTo j h) l) _) b.speed

theorem launch : b.commandAt w b.index=b.tick w := by
  have e := (Queue.Binary.reaches (b.initialAge w) (g.activeTo b.index (by omega))).2.1
  change epoch w+b.stamp w _=age _ (b.current w _).tape at e
  rw [commandAt,e];rfl

theorem cost {u : Word} {a : Bool} (q : b.tape w=a::u) :
    b.commandAt w (b.index+1)=b.tick w+b.rate*Queue.Binary.cost b.program b.index a u := by
  obtain ⟨_,d,r⟩ := Queue.Binary.reaches (b.initialAge w) (g.activeTo b.index (by omega))
  change (b.clock w).E+b.stamp w b.index=age b.index (b.tape w) at d
  change (b.tape w).length≤_ at r
  rw [q] at d r
  have m := Queue.Binary.rawMove _ (b.table w) d r
  obtain ⟨_,_,t,_,p,z,_⟩ := g.command _ (Nat.le_refl _)
  have e : t=Queue.Binary.cost b.program b.index a u := (m t).mp ((p t).mpr rfl)
  rw [←g.launch,commandAt,commandAt,←z,e,←Nat.add_assoc,Nat.mul_add]

theorem decisionCell :
    let x := frame b.line (b.tick w)
    let c := b.clock w
    c.tap (b.index+1)=b.pin ∧ x b.pin=b.bad ∧
    (∀ i v,parse c (Queue.Fast.raw b.program).length x i v=true ↔ b.index=i ∧ v=b.tape w) ∧
    ∃ u,b.tape w=b.target::u :=
  ⟨b.tap_eq w _,g.head,fun i v => by rw [←g.launch,g.unique _ _ _ (by omega)];rfl,g.front⟩

end Matches

end Rule30.Copper.GuardDuet.Board
