import Rule30.MovingReelRetryBand

/-! The ordinary moving rows before and at the scheduled contact
parse to exactly the intended command and tape, among the supported
ranks and capacities. -/
namespace Rule30.MovingReel
namespace Retry
namespace Bridge
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age capacity bits parse)
open Ruler (frame)
open Copper.Fuse (count epoch strobe current payload)
open Pulse (Word)

variable (n : Nat) (v : Bool)

def stamp (k : Nat) := strobe n v true k
def tape (k : Nat) := (current n v true k).tape
def scan (k : Nat) := liveRow n v (stamp n v k)
def fits (k : Nat) (w : Word) :=
  k≤count n ∧ w.length≤capacity (gauge n v) 18 k

theorem stage (k : Nat) (l : k≤count n) :
    (gauge n v).E+stamp n v k=age k (tape n v k) ∧ fits n v k (tape n v k) := by
  have h := Copper.Fuse.lives n v true k (Or.inr l)
  have g := Queue.Binary.reaches (c:=gauge n v)
    (show (gauge n v).E=age 0 (Copper.Fuse.input n v true) by rfl)
    (show Queue.Flare.Focus.Path.live Copper.Flag.program (Copper.Fuse.input n v true) k from
      fun j u => h j (by omega))
  rw [show (Queue.Fast.raw Copper.Flag.program).length=18 by decide] at g
  exact ⟨g.2.1,l,g.2.2⟩

theorem parseAt (k : Nat) (l : k≤count n) (r : Nat) (w : Word) (a : fits n v r w) :
    parse (gauge n v) 18 (scan n v k) r w=true ↔ k=r ∧ w=tape n v k := by
  obtain ⟨e,_,h⟩ := stage n v k l
  exact (transmitted n v _ r a.1 w a.2).trans (Queue.Binary.parsed _ e h r w)

theorem tapeAt (k : Nat) (l : k≤count n) :
    parse (gauge n v) 18 (scan n v k) k (tape n v k)=true :=
  (parseAt n v k l k _ (stage n v k l).2).mpr ⟨rfl,rfl⟩

theorem reached :
    let c := gauge n v
    let y := liveRow n v (epoch n true)
    let i := c.tap (count n+1)
    parse c 18 y (count n) (Copper.Fuse.payload n v true)=true ∧
    (∃w,parse c 18 y (count n) (v::true::w)=true) ∧
    i+↑(dock n).time=(dock n).pin ∧
    y i=v ∧ run (row n v) (dock n).time (dock n).pin=v := by
  have a := tapeAt n v (count n) (Nat.le_refl _)
  rw [scan,stamp,Copper.Fuse.common,tape,Copper.Fuse.generated] at a
  simp only [Copper.Flag.cfg] at a
  have h : parse (gauge n v) 18 (liveRow n v (epoch n true))
      (count n) (Copper.Fuse.payload n v true)=true := a
  obtain ⟨w,g⟩ := Copper.Fuse.generatedPair n v true
  have l : (gauge n v).tap (count n+1)+↑(dock n).time=(dock n).pin := by
    rw [address,Dock.head,Int.sub_add_cancel]
  refine ⟨h,⟨w,by rw [←g];exact h⟩,l,?_,(dock n).contact v⟩
  dsimp only
  rw [liveRow,frame,show 128*epoch n true=(dock n).time by rfl,l]
  exact (dock n).contact v

end Bridge
end Retry
end Rule30.MovingReel
