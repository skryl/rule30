import Rule30.MovingReelTrackRun
import Rule30.CompassQueueFlareReelLatchEntry

/-!
At one recurring three-bit tape the entire initial phase is set
by one site. Setting the site once changes the cycle forever.
-/
namespace Rule30.MovingReel.Track
open Rotor.Front.Pair.Compass.Queue.Flare
open Reel.Latch (Pool opened strip)
open Center.Reverse (word)
open Packet (evolve)
open DoubleRelay.Bobbin.Weave (State)

def pureRow (t : Nat) : Row := fun j=>bit (38+j+39*↑t)
def pin (b : Bool) := if b then pureRow 7 else opened pureRow 0
def short (b : Bool) : State := (b,[false,true,true])
def warm (t : Nat) : Row := fun j=>(evolve strip t).testBit (j+36-↑t).toNat

theorem pool : Pool pureRow := fun _ _ _=>rfl

theorem idle (k : Nat) : run (start false) (7+11*k)=pin true := by
  funext j
  rw [start,←run_add,show reference false=Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.wall from rfl,
    empty,pin,if_pos rfl,pureRow]
  exact same (by omega)

theorem pin_site (b : Bool) : pin b 9=b := by cases b <;> decide +kernel

theorem pin_rest (b : Bool) {j : Int} (l : j≠9) : pin b j=pin true j := by
  cases b
  · rw [pin,if_neg (by decide),opened,Copy.flip,if_neg l];rfl
  rfl

theorem warm_view {t : Nat} (l : t<21) :
    view (run (pin false) t)=view (warm t) := by
  apply nearby
  intro j a b
  have e := ((pool.packed 0).after t (m:=77-2*t) (by omega))
    (j+36-↑t).toNat (by omega)
  rw [show -36+↑t+↑(j+36-↑t).toNat=j by omega] at e
  exact e.symm

theorem warm_belt (t : Nat) : Spark.Full (run (pin false) (21+t)) (8+t) := by
  induction t with
  | zero =>
    have h := (pool.packed 0).after 21 (m:=35) (by decide)
    change word (run (opened pureRow 0) 21) 6 11∈Spark.belt (8%11)
    rw [Cut.chip h (r:=21) (by decide) (by decide)]
    decide +kernel
  | succ t ih =>
    rw [Nat.add_succ,Nat.add_succ]
    apply ih.next
    have h := (pool.lock 0).keep t
    rw [run_add]
    change run (run (opened pureRow 0) 21) t 5=_
    rw [h.1 _ (by decide)]
    apply same
    omega

theorem warm_model (t : Nat) :
    view (run (pin false) (21+t))=ports true ((6+t)%11) := by
  rw [ports,show (2+(6+t)%11)%11=(8+t)%11 by omega]
  apply nearby
  intro j _ l
  rw [model]
  by_cases a : 6≤j
  · rw [if_pos (by simp [a])]
    have q := lows ⟨(8+t)%11,by omega⟩ _ (warm_belt t) ⟨(j-6).toNat,by omega⟩
    dsimp only at q
    rw [Center.word_bit _ _ (by omega),show (6:Int)+↑(j-6).toNat=j by omega] at q
    exact q
  rw [if_neg (by simp [a]),run_add]
  change run (run (opened pureRow 0) 21) t j=_
  rw [((pool.lock 0).keep t).1 _ (by omega)]
  apply same
  omega

end Rule30.MovingReel.Track
