import Rule30.ForwardLoomBraidBell110BobbinExternal

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (compiled)
/-- Search the residue-three sites until the single high field marker. -/
def HeaderAt (x : Row) (d : Nat) := d%5=1 ∧ x ↑(d+7:Nat)=true
def initialData (x : Row) (d : Nat) : Word := List.ofFn fun i : Fin d => x ↑i.val
def age (x : Row) (d : Nat) := Binary.age 0 (initialData x d)
def width (x : Row) (d k : Nat) (v : Word) :=
  k+(max ((age x d).log2+k*20) v.length+3)
def whenAt (x : Row) (d k : Nat) (v : Word) :=
  Binary.age k v+2^width x d k v*(age x d+1)-age x d
def sample (x : Row) (t : Nat) := Ruler.frame x (256*t)

/-- Stop at any differing cell and compare the band above it. A more
westerly witness may require checking a longer band. -/
def Parse (x : Row) (d t k : Nat) (v : Word) :=
  ∃j : Int,j≤↑d ∧ sample x (2^width x d k v) j≠x j ∧
    ∀i,j<i → i≤↑d → sample x t i=sample x (whenAt x d k v) i

theorem headerAt (n : Nat) (w : Word) (d : Nat) :
    HeaderAt (origin n w) d ↔ d=(compiled w).length := by
  rw [HeaderAt]
  by_cases h : d%5=1
  · rw [and_iff_right h,initialSentinel _ _ _ (by omega),endSite,compiled,Fifo.load.length]
    omega
  rw [compiled,Fifo.load.length]
  omega

theorem onTape (n : Nat) (w : Word) :
    initialData (origin n w) (compiled w).length=compiled w := by
  unfold initialData
  apply List.ext_getElem (by rw [List.length_ofFn])
  intro i _ g
  rw [List.getElem_ofFn,fieldAt _ _ _ (by omega)]
  exact input _ _ g

theorem ageAt (n : Nat) (w : Word) :
    age (origin n w) (compiled w).length=(sender n w).E := by
  rw [age,onTape];rfl

theorem countAt (n : Nat) (w : Word) (k : Nat) (v : Word) :
    width (origin n w) (compiled w).length k v=Binary.bits (sender n w) 21 k v := by
  rw [width,ageAt];rfl

theorem timeAt (n : Nat) (w : Word) (k : Nat) (v : Word) :
    whenAt (origin n w) (compiled w).length k v=
      (sender n w).offset (Binary.age k v) (Binary.bits (sender n w) 21 k v) := by
  rw [whenAt,countAt,ageAt];rfl

theorem rawBand (c : Fast.Clock) (t a r : Nat) :
    (∃j : Int,j≤c.d ∧ c.row (2^r) j≠c.x j ∧
      ∀i,j<i → i≤c.d → c.row t i=c.row (c.offset a r) i) ↔
    c.check (c.row t) a r=true := by
  rw [Fast.Clock.check,c.band]
  have e := c.change r
  constructor
  · rintro ⟨j,_,g,p⟩ i l h
    have q : j≤c.tap r := Int.le_of_not_gt (fun u => g (e.2 j u))
    exact p i (by omega) h
  exact fun b => ⟨c.tap r,by unfold Fast.Clock.tap;omega,e.1,b⟩

theorem parses (n : Nat) (w : Word) (t k : Nat) (v : Word) :
    let c := sender n w
    Parse c.x (compiled w).length t k v ↔ Binary.parse c 21 (c.row t) k v=true := by
  dsimp only
  rw [Parse,actual,countAt,timeAt]
  exact rawBand (sender n w) t (Binary.age k v) (Binary.bits (sender n w) 21 k v)

end Rule30.ForwardLoom.Bobbin.Port
