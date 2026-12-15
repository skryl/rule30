import Rule30.CompassBellCrestTempoFieldCarryCarolBlank

/-! One physical bit selects the appropriate offset for the two Binary calibrations. Both have clock period two and exactly the same raw 0110 program. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Fast (Clock)
open Canal.Chime (shape flag program)

def hit (j : Nat) := Canal.Chime.sender (distance j) true
def digit (x : Row) (j : Nat) := run x (time j) (place j+33)
def reader (x : Row) (j : Nat) := if digit x j then hit j else miss j
def strip (x : Row) (j u : Nat) := Ruler.frame (run x (time j)) (2*u)

variable {j u : Nat} {x : Row} {b : Bool}

theorem Band.bit (a : Band x j b) : digit x j=b := by
  rw [digit,←a.load _ (by omega)]
  cases b
  · rw [if_neg (by decide),←medium j _ (by omega),show place j+33=place j+1+↑(32:Nat) by omega,
      Canal.upper]
    decide +kernel
  rw [if_pos rfl,job,sender,←position]
  obtain ⟨e,h⟩ := Canal.Chime.input (distance j) true
  rwa [e] at h

theorem Band.high (a : Band x j true) (l : u≤91) : full (hit j) (strip x j u) u := by
  intro i g
  change i≤Canal.site (distance j)+39+3 at g
  rw [position] at g
  exact a.hot.move (2*u) (i+↑(2*u:Nat)) (by omega)

theorem Band.low (a : Band x j false) : full (miss j) (strip x j 0) 0 := by
  have q : West base (run x (time j)) (place j+1800) := a.load
  have p := West.trans (copyZero j) ((medium j).trim (by omega))
  rw [full,Clock.zero,strip,Ruler.origin]
  change West (quiet j) _ (place j+61+3)
  exact p.trans (q.trim (by omega))

theorem Band.drain (a : Band x j false) : same (miss j) (strip x j 3) 3 := by
  have q : West base (run x (time j)) (place j+1800) := a.load
  have p := West.trans (medium j) (q.trim (by omega))
  intro i g
  change i≤place j+61 at g
  apply Eq.trans (shortZero j _ g)
  exact (p.move 6) (i+6) (by omega)

theorem Band.launch (a : Band x j b) :
    let c := reader x j
    let y := strip x j 0
    y (c.tap 1)=b ∧ Binary.table c 4 y=flag ∧
      (∀i v,Binary.parse c 4 y i v=true ↔ 0=i ∧ v=[b]) ∧
      (Binary.Mark c shape 0 y ↔ b=true) ∧
      (∀d,Binary.Move c shape y d ↔ d=if b then 85 else 3) := by
  dsimp only
  rw [reader,a.bit]
  cases b
  · rw [if_neg (by decide)]
    refine ⟨?_,complete (miss j) (loadMiss j) rfl a.low⟩
    have u := a.low ((miss j).tap 1) (by rw [(tapMiss j).1];change place j+57≤place j+61+3;omega)
    rw [Clock.zero,show (miss j).x=quiet j from rfl] at u
    exact u.symm.trans (tapMiss j).2
  rw [if_pos rfl]
  refine ⟨?_,complete (hit j) (Canal.Chime.loaded _ true) rfl (a.high (by decide))⟩
  obtain ⟨e,h⟩ := Canal.Chime.input (distance j) true
  rw [strip,Ruler.origin,hit,e,position]
  exact a.bit

end Rule30.ForwardLoom.Carol
