import Rule30.MovingReelGauge

/-!
All seventeen admissible marker words, one diagnostic edit, and
both eastern extensions at every step. After eight ticks the marker is restored.
-/
namespace Rule30.MovingReel.Gauge
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Cancel.Feedback (heldAfter andRight)
open Cancel.Feedback.Cascade (Low Stamp)
open Center.Reverse (word short)
open Center.Masks (pre pre_step)

def mask : Nat → Nat
  | 0 => 0x400000000000000040004000400000004000000040000000400040004000000040004000000000004000000040000000400000004000000040004000400
  | 1 => 0x4000400040000000000040004000000040004000000040000000400040000000400040004000000000004000000000000000400000004000000040004000000
  | 2 => 0x4000400000000000000040000000000040004000000040000000400000004000400040000000000000004000000000000000400000004000000040000000400
  | 3 => 0x8000800000000000000080008000000080008000000000000000800080008000800000000000000000008000000000000000800000000000000080008000800
  | 4 => 0x200000000000000020002000000000002000000000000000200020002000000020000000000000002000000000000000200000000000000020002000200
  | 5 => 0x8000000000000000800080000000000080000000000000008000800000000000800000000000000080000000000000008000000000000000800080000000
  | 6 => 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000
  | 7 => 0x20000000000000002000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000002000000000000
  | _ => Cancel.limit 3

def drive (k : Nat) := sample warm 66 k 5
def east (k : Nat) := sample warm 66 k 6
def allowed (z : Row) (k : Nat) := (mask k).testBit (word z 6 9)=true

private theorem closure (k : Fin 8) :
    mask k.val &&& pre 9 (drive k.val) (mask (k.val+1))=mask k.val := by
  decide +revert +kernel

private theorem inputs (k : Fin 8) (v : Fin 512) :
    (mask k.val).testBit v.val=true → drive k.val=true ∨ v.val.testBit 0=east k.val := by
  decide +revert +kernel

variable {z : Row} {k : Nat}

structure Aligned (z : Row) (k : Nat) : Prop where
  west : Low z (run window k)
  set : allowed z k

theorem Aligned.next (h : Aligned z k) (l : k<8) : Aligned (step z) (k+1) := by
  have d : run window k 5=drive k := cell (b:=66) packedWarm (by omega) (by omega)
  have a : run window k 6=east k := cell (b:=66) packedWarm (by omega) (by omega)
  have p := inputs ⟨k,l⟩ ⟨word z 6 9,short ..⟩ h.set
  dsimp only at p
  rw [Center.word_bit z 6 (by decide),Int.natCast_zero,Int.add_zero] at p
  constructor
  · intro j m
    rw [run,step,step,h.west _ (by omega),h.west _ m]
    by_cases e : j+1<6
    · rw [h.west _ e]
    rw [show j=5 by omega,show (5:Int)+1=6 by decide,d,a]
    rcases p with r|r
    · rw [localRule,localRule,r,Bool.true_or,Bool.true_or]
    rw [r]
  apply pre_step z 5 9
  rw [h.west _ (by decide),d]
  exact andRight (closure ⟨k,l⟩) h.set

theorem track (f : Low z pulse) (h : allowed z 0) (l : k≤8) : Aligned (run z k) k := by
  induction k with
  | zero => exact ⟨fun j m=>by rw [run,run,window,if_pos m,f j m],h⟩
  | succ k ih => exact (ih (by omega)).next (by omega)

theorem west {j : Int} (l : j<6) : run window 8 j=bit (Cancel.color 3+(j-6)) := by
  by_cases m : -58≤j
  · rw [cell (b:=66) packedWarm (by omega) (by omega)]
    have e : ∀i : Fin 64,sample warm 66 8 (-58+↑i.val)=
        bit (Cancel.color 3+(-58+↑i.val-6)) := by decide +kernel
    have q := e ⟨(j+58).toNat,by omega⟩
    dsimp only at q
    rwa [show (-58:Int)+↑(j+58).toNat=j by omega] at q
  have g : run window 8 j=run ether (457+8) j := by
    rw [run_add]
    apply light_cone
    intro i a b
    rw [window,if_pos (by omega),pulse,if_neg (by omega),Cancel.Feedback.wall,periodic]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [g,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold Cancel.color;omega)

theorem renew (f : Low z pulse) (h : allowed z 0) : Cancel.Held (run z 8) 3 := by
  have q := track f h (Nat.le_refl 8)
  exact ⟨fun _ l=>(q.west _ l).trans (west l),q.set⟩

theorem silent (f : Low z pulse) (h : allowed z 0) (k : Nat) : ¬lit (run z k) := by
  by_cases l : k<8
  · have q := (track f h (Nat.le_of_lt l)).west
    rw [lit,q _ (by decide),q _ (by decide),q _ (by decide),q _ (by decide)]
    rw [←lit,seen (b:=66) packedWarm (by omega) (by omega)]
    exact (by unfold lit;decide +kernel : ∀i : Fin 8,¬lit (sample warm 66 i.val)) ⟨k,l⟩
  rw [show k=8+(k-8) by omega,run_add]
  exact (heldAfter (renew f h) (by decide) _).1.quiet (by decide) (by unfold Cancel.color;omega)

end Rule30.MovingReel.Gauge
