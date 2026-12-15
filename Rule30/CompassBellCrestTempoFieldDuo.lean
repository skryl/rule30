import Rule30.CompassBellCrestTempoFieldTapRead

/-! Repeated Field gates followed by one positive-polarity Flare
key. The western word is fixed independently of every operand. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def station := Focus.station 160
def lastBit := Key.tap station
def place (k : Nat) := lastBit-1+↑k
def key := Key.destination (fun _ => false) 0 station true

theorem opening : Key.Open key station true := by
  have h := Key.opens (fun _ => false) 0 station true
  rwa [(Key.reaches ..).1] at h

theorem guard : key (lastBit-1)=false := by
  rw [key,Key.destination,if_neg (by unfold lastBit Key.tap;omega),
    if_pos (by unfold lastBit;omega),
    show (lastBit-1-Key.address station).toNat=16 by unfold lastBit Key.tap;omega]
  decide +kernel

def wire : Nat → Row
  | 0 => key
  | k+1 => Exit.paint (place (k+1)) (wire k)

def Shell (x : Row) (k : Nat) := ∀i<place k,x i=wire k i

variable {x : Row} {k t : Nat}

theorem prev (k : Nat) : place (k+1)-1=place k := by unfold place;omega

theorem Shell.ready (s : Shell x (k+1)) :
    Exit.Fitted x (place (k+1)) (wire k) := by
  intro i hi
  rw [s i hi,wire]

theorem Shell.next (s : Shell x (k+1)) : Shell (run x 8) k := by
  have g := s.ready.next
  rwa [prev] at g

theorem Shell.alter (s : Shell x k) {i : Int} (l : place k≤i) :
    Shell (flip x i) k := by
  intro u hu
  rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega),s u hu]

theorem Shell.opens (s : Shell x 0) (l : x (lastBit-1)=false) :
    Key.Open x station true := by
  apply Key.preserved opening
  intro i hi
  by_cases a : i<lastBit-1
  · exact s i (by unfold place;omega)
  rw [show i=lastBit-1 by unfold lastBit at *;omega,l,guard]

theorem beginsAt (a : Key.Open (run x t) station true) (m : t≤160) : Key.begins x := by
  obtain ⟨u,j,g,l⟩ := Key.displacement a
  have f : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 by rfl,
    show Key.address station=16782 by decide] at l
  refine ⟨Key.phase j+(2-u),?_⟩
  intro i hi
  rw [g.1 i (by omega)]
  congr 1
  omega

theorem lower (a : Key.Open (run x 160) station true) : Base x (Flare.site 0) 47 := by
  apply Key.exterior a <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
