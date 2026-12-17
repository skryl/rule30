import Rule30.BobbinPinVeto

/-! The very same prepared row implements the five-rule binary queue clock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def input (a b : Bool) : Word := [a,b,false]

theorem dyad (j : Nat) : rate*2^j%13≠0 := by
  have a (k : Nat) : 2^k%13≠0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  rw [show rate=2^8 by decide,←Nat.pow_add]
  exact a _

def clock (a b : Bool) : Clock where
  x := load a b
  d := 0
  P := rate
  E := age 0 (input a b)
  B j := Copper.locate (load a b) 0 base (rate*2^j)
  H i h := by
    have v := (ceiling a b).run 256
    rw [returnWord.2.1] at v
    rw [show i=0+↑i.toNat by omega]
    exact (v _).trans (ceiling a b _).symm
  L j := Copper.found (west a b) (by decide : base≤0) (dyad j)

theorem loaded (a b : Bool) : Queue.Binary.Loaded (clock a b) source := by
  rw [Queue.Binary.Loaded,tableWord,Queue.Binary.table,List.length_ofFn]
  apply List.ext_getElem
  · simp
  intro i h u
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact ceiling a b i

theorem tapped (a b : Bool) : (clock a b).tap 4=pin := by
  have v := Ruler.front ((clock a b).change 4) openAt
  change Rightmost (frame (frame (load a b) 4096) openAt)
    (frame (load a b) openAt) _ at v
  rw [←Ruler.add,Nat.add_comm,Ruler.add,prepared] at v
  exact v.unique ((stageTop a b).changed (continuation a b))

def live (a b : Bool) := Queue.Flare.Focus.Path.live source (input a b)
def elapsed (a b : Bool) := Queue.Binary.elapsed source (input a b)
def time (a b : Bool) (j : Nat) := rate*elapsed a b j
def moving (a b : Bool) (j : Nat) := view (run (row a b) (time a b j)) (time a b j)

theorem seen (a b : Bool) (j : Nat) :
    moving a b j=(clock a b).row (elapsed a b j) := physical _ _ _

theorem unique (a b : Bool) (h : live a b i) (j : Nat) (v : Word) :
    Queue.Binary.parse (clock a b) (Queue.Fast.raw source).length (moving a b i) j v=true ↔
      i=j ∧ v=line source (input a b) i := by
  rw [seen]
  obtain ⟨_,p,q⟩ := Queue.Binary.reaches (c:=clock a b) rfl h
  exact Queue.Binary.parsed _ p q _ _

theorem advance (a b : Bool) (h : live a b (i+1)) :
    ∃ d,0<d ∧ (∀ s,Queue.Binary.Move (clock a b) (Queue.Fast.shape source)
      (moving a b i) s ↔ s=d) ∧ time a b (i+1)=time a b i+rate*d ∧
      moving a b (i+1)=frame (moving a b i) (rate*d) := by
  obtain ⟨_,_,d,p,q,e,_⟩ := Queue.Binary.move (loaded a b) rfl h
  change elapsed a b i+d=elapsed a b (i+1) at e
  rw [seen,seen,time,time,←e,Nat.mul_add,Queue.Fast.Clock.add]
  exact ⟨d,p,q,rfl,rfl⟩

theorem date (a b : Bool) (h : live a b i) :
    age 0 (input a b)+elapsed a b i=age i (line source (input a b) i) :=
  (Queue.Binary.reaches (c:=clock a b) rfl h).2.1

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
