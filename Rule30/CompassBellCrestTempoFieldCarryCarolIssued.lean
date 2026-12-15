import Rule30.CompassBellCrestTempoFieldCarryCarolSource

/-! Each local job reads exactly the exposed head of the compiled program. Its complete singleton successor is the word appended by the corresponding actual Siren instruction. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Flare.Carry
open Rotor.Front.Pair.Compass

def atPop (w : Word) (j : Nat) := Siren.after (Clave.compiled w) (4*stage j)
def added (b : Bool) := (CTS.next (CTS.initial Canal.Chime.program [b])).tape
def launch (w : Word) := row (controls w)

variable {j : Nat} {w : Word}

theorem pass (h : Earlier (controls w) j) :
    (atPop w j).tape=Siren.encode (Clave.go (Clave.begin w) (stage j)).tape := by
  apply Clave.atStep
  intro i l a
  obtain ⟨k,rfl,q⟩ := (test w i).mp ((Clave.marking _).mp a)
  rw [h k (by unfold stage at l;omega)] at q;contradiction

theorem exposed (h : Earlier (controls w) j) :
    (atPop w j).tape=controls w j::(atPop w j).tape.tail := by
  rw [pass h]
  have a := (pop w j).2
  cases e : (Clave.go (Clave.begin w) (stage j)).tape with
  | nil => rw [e] at a;contradiction
  | cons b u =>
    rw [e,List.head?_cons] at a
    rw [Option.some.inj a];rfl

theorem phase (j : Nat) : Bell.phase Clave.target (stage j)=Clave.target.mark := by
  apply Fin.ext
  change stage j%8=5
  unfold stage;omega

theorem emits (j : Nat) (b : Bool) :
    Bell.emit (Siren.target Clave.target) (4*stage j) b=added b := by
  rw [Siren.main,Siren.active,if_pos (phase j)]
  cases b <;> rfl

theorem issued (h : Earlier (controls w) j) :
    (CTS.next (atPop w j)).tape=(atPop w j).tape.tail++added (controls w j) := by
  have e : (atPop w j).tape≠[] := by rw [exposed h];exact List.cons_ne_nil _ _
  rw [atPop,Clave.compiled,Siren.start,Siren.after,Seal.begin] at e
  obtain ⟨_,v,_,_,q⟩ := Seal.prior e
  rw [Nat.zero_add] at q
  change atPop w j=Seal.state (Siren.target Clave.target) (4*stage j) v at q
  have a := exposed h
  rw [q] at a
  change v=controls w j::v.tail at a
  rw [q,a,Seal.consume,emits];rfl

def delivery (x : Row) (j : Nat) := if digit x j then 85 else 3

theorem live (h : Earlier (controls w) j) :
    let x := launch w
    let c := reader x j
    let y := atPop w j
    let z := strip x j (delivery x j)
    y.tape.head?=some (digit x j) ∧
    (∀d,Binary.Move c Canal.Chime.shape (strip x j 0) d ↔ d=delivery x j) ∧
    (∀u,Binary.parse c 4 z 1 u=true ↔ (CTS.next y).tape=y.tape.tail++u) := by
  have a : Band (launch w) j (controls w j) := band h
  dsimp only
  rw [delivery,a.bit]
  refine ⟨by rw [exposed h];rfl,a.successor.1,?_⟩
  intro u
  rw [a.successor.2 1 u,issued h,List.append_cancel_left_eq,and_iff_right rfl]
  exact eq_comm

end Rule30.ForwardLoom.Carol
