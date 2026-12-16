import Rule30.TrackFrontAlarm
import Rule30.CompassQueueFlarePortReady
import Rule30.Packet

/-! The three bits 001 preserve the entire western Flare region.
A single physical bit compresses the eight possible inputs. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


def Ready (x : Row) (a : Int) := Base x a 86
def Clear (x : Row) (a : Int) := word x a 3=4

def scan : Nat → Nat
  | 0 => 0x1010
  | 1 => 0x4040
  | 2 => 0x404
  | 3 => 0x8880
  | 4 => 0x202
  | 5 => 0x4404
  | 6 => 0x8888
  | 7 => 0x2222
  | 8 => 0x5414
  | 9 => 0xc8c8
  | 10 => 0x1515
  | 11 => 0xd9c1
  | _ => 0

private theorem table : ∀t : Fin 11,
    Valid (86+39*↑t.val) false 4 (scan t.val) (scan (t.val+1)) := by decide +kernel

variable {x : Row} {a i : Int} {t : Nat}

theorem carry (h : Ready x a) (c : Clear x a) (b : t≤11) :
    Band (run x t) a (86+39*↑t) 4 (scan t) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    have e := crop x a 3
    rw [show word x a 3=4 from c] at e
    have d : ∀v : Fin 16,v.val%8=4 → (scan 0).testBit v.val=true := by decide +kernel
    exact ⟨h,d ⟨word x a 4,short ..⟩ e⟩
  | succ t ih =>
    have g := (ih (by omega)).next (table ⟨t,by omega⟩)
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show 86+39*↑t+39=(86:Int)+39*↑(t+1:Nat) by omega] at g
    exact g

theorem rearm (h : Ready x a) (c : Clear x a) : Ready (run x 11) a :=
  (carry h c (t:=11) (by decide)).1.phase (by decide)

open Packet (Has evolve)
open Plan.Packed (join)

theorem sample (h : Ready x a) :
    run x 6 (a-1)=true ↔ ¬Clear x a := by
  have l : Has x (a-7) 7 39 := by
    have z : ∀k : Fin 7,(39:Nat).testBit k.val=bit (79+↑k.val) := by decide +kernel
    intro k e
    rw [z ⟨k,e⟩,h _ (by omega)]
    dsimp only;congr 1;omega
  have r : Has x (a-7+↑(7:Nat)) 6 (word x a 6) := by
    rw [show a-7+↑(7:Nat)=a by omega]
    exact fun _ b => word_bit _ _ b
  have w := (l.append r).after (m:=1) 6 (by decide) 0 (by decide)
  have y : ∀v : Fin 64,(evolve (join 1 7 39 v.val) 6).testBit 0=true ↔
      v.val%8≠4 := by decide +kernel
  rw [show a-7+↑(6:Nat)+↑(0:Nat)=a-1 by omega] at w
  rw [←w,Clear,←Port.shrink x a 6 3 (by decide)]
  exact y ⟨word x a 6,short ..⟩

end Rule30.Coupler.Triad
