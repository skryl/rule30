import Rule30.BobbinCrossingRay

/-! The marked ray really is tap four of the binary five-rule carrier. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def clock (n : Nat) (a b : Bool) : Clock where
  x := load n a b
  d := 0
  P := rate
  E := age 0 (Pin.input a b)
  B j := Copper.locate (load n a b) 0 (floor n) (rate*2^j)
  H i h := by
    have v := (ceiling n a b).run 256
    rw [Pin.returnWord.2.1] at v
    rw [show i=0+↑i.toNat by omega]
    exact (v _).trans (ceiling n a b _).symm
  L j := Copper.found (west n a b)
    (by unfold floor base pin;omega : floor n≤0) (Pin.dyad j)

theorem loaded (n : Nat) (a b : Bool) : Queue.Binary.Loaded (clock n a b) source := by
  rw [Queue.Binary.Loaded,Pin.tableWord,Queue.Binary.table,List.length_ofFn]
  apply List.ext_getElem
  · simp
  intro i h u
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact ceiling n a b i

theorem tapped (n : Nat) (a b : Bool) : (clock n a b).tap 4=pin := by
  have v := Ruler.front ((clock n a b).change 4) (opening n)
  change Rightmost (frame (frame (load n a b) 4096) (opening n))
    (frame (load n a b) (opening n)) _ at v
  rw [←Ruler.add,Nat.add_comm,Ruler.add,prepared] at v
  exact v.unique ((stageTop a b).changed (continuation a b))

def now (n : Nat) (a b : Bool) (i : Nat) := real n a b (Pin.time a b i)
def moving (n : Nat) (a b : Bool) (i : Nat) := view n (now n a b i) (Pin.time a b i)
def parse (n : Nat) (a b : Bool) (i : Nat) (z : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock n a b) (Queue.Fast.raw source).length (view n z (Pin.time a b i)) j v=true

theorem seen (n : Nat) (a b : Bool) (j : Nat) :
    moving n a b j=(clock n a b).row (Pin.elapsed a b j) := physical _ _ _ _

theorem unique (n : Nat) (a b : Bool) (h : Pin.live a b i) (j : Nat) (v : Word) :
    parse n a b i (now n a b i) j v ↔ i=j ∧ v=line source (Pin.input a b) i := by
  unfold parse
  rw [show view n (now n a b i) (Pin.time a b i)=moving n a b i by rfl,seen]
  obtain ⟨_,p,q⟩ := Queue.Binary.reaches (c:=clock n a b) rfl h
  exact Queue.Binary.parsed _ p q _ _

theorem advance (n : Nat) (a b : Bool) (h : Pin.live a b (i+1)) :
    ∃ d,0<d ∧ (∀ s,Queue.Binary.Move (clock n a b) (Queue.Fast.shape source)
      (moving n a b i) s ↔ s=d) ∧ Pin.time a b (i+1)=Pin.time a b i+rate*d ∧
      moving n a b (i+1)=frame (moving n a b i) (rate*d) := by
  obtain ⟨_,_,d,p,q,e,_⟩ := Queue.Binary.move (loaded n a b) rfl h
  change Pin.elapsed a b i+d=Pin.elapsed a b (i+1) at e
  rw [seen,seen,Pin.time,Pin.time,←e,Nat.mul_add,Queue.Fast.Clock.add]
  exact ⟨d,p,q,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
