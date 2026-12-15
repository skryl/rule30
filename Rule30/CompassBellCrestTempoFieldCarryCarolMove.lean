import Rule30.CompassBellCrestTempoFieldCarryCarolSlots

/-! Actual complete moves at the live Binary jobs. A true input gives the full four-letter output on its next data rays and the high pair twelve ticks later. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (shape flag key program)
variable {j u : Nat} {x : Row} {b : Bool}

theorem Band.empty (a : Band x j false) :
    let c := reader x j
    let y := strip x j 3
    (∀i v,Binary.parse c 4 y i v=true ↔ 1=i ∧ v=[]) ∧
      ∀d,¬Binary.Move c shape y d := by
  dsimp only
  rw [reader,a.bit,if_neg (by decide)]
  have q := a.drain.read (k:=1) (u:=[]) rfl (Nat.zero_le _)
  refine ⟨q,?_⟩
  rintro d ⟨i,b,v,g,_⟩
  have r : b::v=[] := ((q i (b::v)).mp g).2
  exact List.cons_ne_nil _ _ r

theorem Band.published (a : Band x j true) :
    let c := reader x j
    let y := strip x j 85
    let z := strip x j 91
    (∀u<85,Binary.parse c 4 (strip x j u) 1 flag≠true) ∧
    (∀i v,Binary.parse c 4 y i v=true ↔ 1=i ∧ v=flag) ∧
    (y (c.tap 2),y (c.tap 3),y (c.tap 4),y (c.tap 5))=key ∧
    (∀d,Binary.Move c shape y d ↔ d=6) ∧
    (∀i v,Binary.parse c 4 z i v=true ↔ 2=i ∧ v=Canal.Chime.tail) ∧
    (z (c.tap 3)=true ∧ z (c.tap 4)=true) := by
  dsimp only
  rw [reader,a.bit,if_pos rfl]
  obtain ⟨_,_,p,q,b,d,f,g⟩ := Canal.Chime.issue (distance j)
  have v := a.high (u:=85) (by decide)
  have w := a.high (u:=91) (by decide)
  have r (i : Nat) : (hit j).tap i≤(hit j).d+3 := by unfold Fast.Clock.tap;omega
  refine ⟨fun u l e => p u l (((a.high (by omega)).short.parse 1 flag).mp e),
    fun i z => (v.short.parse i z).trans (q i z),?_,fun t => (v.move t).trans (d t),
    fun i z => (w.short.parse i z).trans (f i z),?_⟩
  · rw [←v _ (r 2),←v _ (r 3),←v _ (r 4),←v _ (r 5)]
    exact b
  rw [←w _ (r 3),←w _ (r 4)]
  exact g

theorem Band.successor (a : Band x j b) :
    let c := reader x j
    let n := if b then 85 else 3
    let out := (CTS.next (CTS.initial program [b])).tape
    (∀d,Binary.Move c shape (strip x j 0) d ↔ d=n) ∧
    (∀i v,Binary.parse c 4 (strip x j n) i v=true ↔ 1=i ∧ v=out) := by
  refine ⟨a.launch.2.2.2.2,?_⟩
  cases b
  · exact a.empty.1
  exact a.published.2.1

theorem Band.front (a : Band x j true) :
    run x (time j+182) (place j+212)=true ∧ run x (time j+182) (place j+210)=true := by
  have g := a.hot.move 182
  have u := Canal.Chime.front (distance j)
  rw [position] at u
  rw [run_add,←g _ (by omega),←g _ (by omega)]
  exact u

end Rule30.ForwardLoom.Carol
