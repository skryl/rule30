import Rule30.BobbinContactTransport

/-! The same five-rule reader on each row. The first literal controls the fifteenth tap position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def clock (n : Nat) (a b : Bool) : Clock where
  x := patch n a b
  d := 0
  P := Pin.rate
  E := age 0 (Pin.input a b)
  B j := Copper.locate (patch n a b) 0 (lower n) (Pin.rate*2^j)
  H i h := by
    have v := (header n a b).run 256
    rw [Pin.returnWord.2.1] at v
    rw [show i=0+↑i.toNat by omega]
    exact (v _).trans (header n a b _).symm
  L j := Copper.found (west n a b)
    (by unfold lower Crossing.floor Crossing.base pin;omega : lower n≤0) (Pin.dyad j)

theorem loaded (n : Nat) (a b : Bool) : Queue.Binary.Loaded (clock n a b) source := by
  rw [Queue.Binary.Loaded,Pin.tableWord,Queue.Binary.table,List.length_ofFn]
  apply List.ext_getElem
  · simp
  intro i h u
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact header n a b i

theorem tapped (n : Nat) (b : Bool) : (clock n true b).tap 15=Echo.front 21 := by
  have e := (clock n true b).change 15
  have l : walk (bits true b) ((clock n true b).P*2^15)=(bits true b ^^^ 1) := by
    rw [show (clock n true b).P*2^15=8388608 by change 256*2^15=8388608;decide +kernel]
    exact half true b
  exact e.unique ((top n true b).changed l)

theorem moved (n : Nat) (b : Bool) : (clock n false b).tap 15<Echo.front 21 := by
  have e := ((clock n false b).change 15).1
  have l : walk (bits false b) ((clock n false b).P*2^15)=(bits false b) := by
    rw [show (clock n false b).P*2^15=8388608 by change 256*2^15=8388608;decide +kernel,
      half,Bool.toNat_false,Nat.xor_zero]
  by_cases f : (clock n false b).tap 15<Echo.front 21
  · exact f
  exact False.elim (e ((top n false b).returns (k:=0) (by rw [l]) _ (by omega)))

def view (n : Nat) := Crossing.view (delay n)

theorem physical (n : Nat) (a b : Bool) (t : Nat) :
    view n (real n a b t) t=frame (patch n a b) t := by
  funext i
  rw [view,real,row,Crossing.view,Copper.translate,Crossing.point,
    show base n+(i+↑t-Crossing.base (delay n))=i+↑t by unfold base;omega]
  rfl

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
      (moving n a b i) s ↔ s=d) ∧ Pin.time a b (i+1)=Pin.time a b i+Pin.rate*d ∧
      moving n a b (i+1)=frame (moving n a b i) (Pin.rate*d) := by
  obtain ⟨_,_,d,p,q,e,_⟩ := Queue.Binary.move (loaded n a b) rfl h
  change Pin.elapsed a b i+d=Pin.elapsed a b (i+1) at e
  rw [seen,seen,Pin.time,Pin.time,←e,Nat.mul_add,Queue.Fast.Clock.add]
  exact ⟨d,p,q,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
