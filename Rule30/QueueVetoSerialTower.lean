import Rule30.QueueVetoSerialPhase

/-! Deterministic installation of further, strictly later contacts.
Each step preserves a long segment of the initial row, a complete
observation window, and the full trajectories of earlier addresses. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

structure Setup where
  p : CTS.Program
  w : Word
  b : Deck
  L : Nat
  goal : Nat → Nat
  grows : ∀i,i≤goal i
  live : ∀k,line p w k≠[]
  ready : b.At w

structure Stage where
  deck : Deck
  limit : Nat

def radius (t : Nat) := 2^(2*(t+1+1034844+2097152))
def retain (s H : Nat) :=
  finish s H + radius (s+deadline H) + radius (s+deadline H)*radius (s+deadline H)

namespace Setup

variable (a : Setup) (m : Stage)

def ticket := m.limit+a.w.length+900+(m.deck.z+m.deck.c.tap 0).toNat
def command := a.goal (a.ticket m)
def openAt := m.deck.whenAt a.p a.w (a.command m) m.limit
def size := m.deck.sizeAt a.p a.w (a.command m) m.limit
def handoff := a.openAt m+deadline (a.size m)

def next : Stage :=
  ⟨m.deck.extend a.p a.w (a.command m) m.limit,retain (a.openAt m) (a.size m)⟩

def stage : Nat → Stage
  | 0 => ⟨a.b,a.L⟩
  | i+1 => a.next (stage i)

theorem rankAfter : m.limit<a.command m ∧ a.w.length≤a.command m+1 ∧
    m.deck.axis (a.command m)≤-884-(m.limit:Int) := by
  have z : a.ticket m≤a.command m := a.grows _
  have v := m.deck.bound (rank (a.command m))
  unfold ticket at z
  unfold Deck.axis
  unfold rank at *
  omega

theorem early : a.command m<a.openAt m := by
  let k := a.command m
  have v : 2^k≤Rekey.span a.p k := by
    unfold Rekey.span
    rw [show (8:Nat)=2^3 by decide,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u := large (m.deck.axis k) (Deck.budget a.p k m.limit) k
    (m.deck.residue a.p a.w k)
  unfold offset Deck.budget at u
  change k<32*retry (m.deck.axis k) (Deck.budget a.p k m.limit) k
    (m.deck.residue a.p a.w k)
  unfold Deck.budget
  have q := Nat.lt_two_pow_self (n:=k)
  omega

theorem growth : m.limit<(a.next m).limit ∧ a.command m<a.command (a.next m) := by
  have f := (a.rankAfter m).1
  have g := a.early m
  have z := (a.rankAfter (a.next m)).1
  have l : a.openAt m≤(a.next m).limit := by unfold next retain finish;dsimp only; omega
  omega

theorem horizon : finish (a.openAt m) (a.size m)≤(a.next m).limit := by
  change _≤retain _ _
  unfold retain
  omega

theorem higher : (a.next m).deck.z=m.deck.z ∧ (a.next m).deck.c.d=m.deck.c.d := ⟨rfl,rfl⟩

theorem step : m.deck.Extends (a.command m) (a.next m).deck ∧
    Preserves (a.next m).deck.x m.deck.x m.limit :=
  ⟨m.deck.extendsAt ..,m.deck.preserves _ _ _ _ (a.rankAfter m).2.2⟩

theorem gate : cut (a.openAt m) (a.size m)=m.deck.axis (a.command m) :=
  m.deck.point ..

theorem tall : 1≤a.size m := m.deck.tall ..

theorem tail : ∃u r,0<r ∧ u+r≤radius (a.handoff m) ∧
    HiddenTile.Birch.Exterior (a.next m).deck.x u r := by
  apply Chorus.exterior (t:=a.handoff m)
  change Chorus.Fits (run (prepare m.deck.x (a.openAt m) (a.size m)) (a.openAt m+deadline _))
  rw [run_add,loaded _ _ _ (a.tall m)]
  exact Chorus.covered (wire _ _ (a.tall m)).input.toReadyAt

theorem prepared (i : Nat) : (a.stage i).deck.At a.w := by
  induction i with
  | zero => exact a.ready
  | succ i ih => exact (a.step (a.stage i)).1.loaded (a.rankAfter _).2.1 ih

theorem advances (i : Nat) : i≤(a.stage i).limit := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [stage]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (a.growth _).1)

theorem origins (i : Nat) :
    (a.stage i).deck.z=a.b.z ∧ (a.stage i).deck.c.d=a.b.c.d := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [stage]
    exact ⟨(a.higher _).1.trans ih.1,(a.higher _).2.trans ih.2⟩

end Setup

end Rule30.QueueVeto.Serial
