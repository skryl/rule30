import Rule30.QueueVetoBothSource

/-! Seven address ranks of the actual Rule 30 computation.
The initial word is calibrated from a single-cell Train. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open Watched.Control.Motion.Vault (Ray.walk)

def seed : Row := fun i => decide (i=0)

theorem blank : Top seed (-15) 0x8000 := by
  intro i
  change decide ((-15:Int)+↑i=0)=((2:Nat)^15).testBit i
  rw [Nat.testBit_two_pow]
  by_cases e : i=15
  · subst i;decide
  rw [decide_eq_false (by omega),decide_eq_false (by omega)]

def train : HeadContact.Train where
  seed := seed
  site := 0
  period := 1
  active := by decide
  start := ⟨by decide,fun _ l => decide_eq_false (by omega)⟩
  ready := blank.returns (k:=15) (P:=1) (by decide +kernel)

def offset : Nat → Nat
  | 0 => 14
  | 1 => 12
  | 2 => 11
  | 3 => 9
  | 4 => 8
  | 5 => 6
  | _ => 0

theorem taps (i : Fin 7) : train.ray i.val= -15+↑(offset i.val) := by
  let j := i.val
  have a : Rightmost (train.phase (2^j)) train.seed (train.ray j) := by
    have h := train.armed j 1
    have v := train.value j 1
    rw [Nat.mul_one] at h v
    have lo := (train.bounds j).1
    exact ⟨by rw [v,train.start.2 _ (by unfold HeadContact.Train.ray;omega)];decide,h⟩
  have u : Ray.walk (0x8000 >>> offset i.val) (1*2^i.val)=(0x8000 >>> offset i.val) ^^^ 1 :=
    (by decide +kernel : ∀k : Fin 7,
      Ray.walk (0x8000 >>> offset k.val) (1*2^k.val)=(0x8000 >>> offset k.val) ^^^ 1) i
  exact a.unique ((blank.higher _).changed u)

def origin := Tidepool.start date+↑prefixBits
def view (a b : Bool) : View := fun t i =>
  run (row a b) t (origin+↑(offset i)+↑t)

variable (a b : Bool)

theorem start : Top (row a b) origin (data a b) := by
  intro i
  rw [origin,Int.add_assoc,row,Tidepool.literal _ _ _ (by omega),feed,
    show ((prefixBits:Int)+↑i).toNat=prefixBits+i by omega,
    ←Nat.testBit_shiftRight,show literal a b >>> prefixBits=data a b by cases a <;> cases b <;> decide]

theorem aligned : Top (train.phase (phase a b)) (-15) (data a b) := by
  have h := blank.run (1*phase a b)
  rw [show Ray.walk 0x8000 (1*phase a b)=data a b by cases a <;> cases b <;> decide +kernel] at h
  exact h

theorem timing (t : Nat) (i : Fin 7) :
    view a b t i.val=Needle.table train (phase a b) t i.val := by
  have q := ((start a b).run t (offset i.val)).trans (((aligned a b).run t (offset i.val)).symm)
  rw [Needle.table,taps,HeadContact.Train.phase,Nat.mul_add,Ruler.add,show train.period*t=t by change 1*t=t;omega]
  exact q

theorem bits (i : Fin 7) : view a b 0 i.val=rankBit a b i.val := by
  rw [view,Int.natCast_zero,Int.add_zero,run,start]
  exact (by decide +kernel : ∀a b,∀i : Fin 7,
    (data a b).testBit (offset i.val)=rankBit a b i.val) a b i

theorem cycleAt (t : Nat) (i : Fin 7) :
    view a b (t+640) i.val=view a b t i.val := by
  have h : 2^(i.val+1) ∣ 640 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i.val+1≤7 by omega)) (by decide)
  rw [timing,timing,Needle.table,Needle.table,←Nat.add_assoc,Needle.repeats train _ _ _ h]

theorem rawCounts : Counts (view a b) 7 := by
  intro i h t l
  let j : Fin 7 := ⟨i,h⟩
  rw [timing _ _ _ j,timing _ _ _ j,timing _ _ _ j]
  exact Needle.counts train (phase a b) 7 i h t l

end Rule30.QueueVeto.Both
