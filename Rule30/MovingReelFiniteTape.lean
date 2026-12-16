import Rule30.MovingReelFiniteClock

/-! Every live source step is parsed on the actual evolving row. The joint pulse is one of the generated letters. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite

open Rotor.Front.Pair.Compass
open Ruler (frame)
open Queue.Flare.Focus.Path (live)
open Queue.Binary (parse Move)
open Copper.Fuse (count epoch strobe current)
set_option maxRecDepth 5000
variable (n k : Nat) (v : Bool)

theorem physical (t : Nat) (i : Int) :
    (gauge n k v).row t i=run (row n k v) (128*t) (i+↑(128*t:Nat)) := by
  simp only [Queue.Fast.Clock.row,gauge,frame]

theorem advance (i : Nat) (l : live Copper.Flag.program (Copper.Fuse.input n v true) (i+1)) :
    let c := gauge n k v
    let t := strobe n v true i
    let s := current n v true i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ z,0<z ∧ (∀d,Move c Copper.Flag.shape (c.row t) d ↔ d=z) ∧
      t+z=strobe n v true (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+z) := by
  have z := Queue.Binary.move (table n k v) rfl l
  rw [show (Queue.Fast.raw Copper.Flag.program).length=18 by decide,
    show Queue.Fast.shape Copper.Flag.program=Copper.Flag.shape by decide] at z
  exact z

theorem joint :
    let c := gauge n k v
    let y := c.row (epoch n true)
    let i := c.tap (count n+1)
    let d := dock n k
    parse c 18 y (count n) (Copper.Fuse.payload n v true)=true ∧
    (∃w,parse c 18 y (count n) (v::true::w)=true) ∧
    (Copper.Flag.Contains c y ↔ Copper.Duo.active v true) ∧
    i+↑d.time=d.pin ∧ y i=v ∧ run (row n k v) d.time d.pin=v := by
  have h := advance n k v _ (Copper.Fuse.lives n v true (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [Copper.Fuse.common] at h
  have y := h.2.1
  rw [Copper.Fuse.generated] at y
  obtain ⟨w,g⟩ := Copper.Fuse.generatedPair n v true
  have l : (gauge n k v).tap (count n+1)+↑(dock n k).time=(dock n k).pin := by
    rw [address,Dock.head,Int.sub_add_cancel]
  refine ⟨y,⟨w,by rw [←g];exact y⟩,(Copper.Flag.decoded h.1).2.symm.trans
    (Copper.Fuse.marked _ _ _),l,?_,contact _ _ _⟩
  rw [physical,show 128*epoch n true=(dock n k).time by rfl,l,row,contact]

end Finite
end Retry
end Rule30.MovingReel
