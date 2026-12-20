import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeGain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Both literal records resynchronize the inverse carry in every
clock phase. This gives a bound on how far the finite prefix can
extend into a periodic arithmetic suffix during initialization.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def small (k : Nat) : Nat := match k%12 with
  | 0 => 0x3e28 | 1 => 0x9d8 | 2 => 0x3847 | 3 => 0x27bc
  | 4 => 0x1a53 | 5 => 0x5ad | 6 => 0x3c62 | 7 => 0x241d
  | 8 => 0x1c04 | 9 => 0x33fb | 10 => 0xd25 | _ => 0x2db

def value (k : Nat) (b : Bool) := if b then (Ripple.wheel k).1 else small k
def phase (k : Nat) := (Ripple.wheel k).2

def field (k : Nat) : List Bool → Tape → Tape
  | [],s => s
  | b::t,s => Rec.concat (value k b).testBit (extent b) (field k t s)

variable {p : Carry} {w : List Bool} {b : Bool}

theorem rawField (w : List Bool) (s : Tape) : field 0 w s=prefixTape w s := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [field,prefixTape,ih];cases b <;> rfl

theorem reset (k : Nat) (b : Bool) (p : Carry) :
    Shadow.Control.carry p (value k b).testBit (extent b)=phase k := by
  cases b
  · have f (j : Fin 12) (q : Carry) :
        Shadow.Control.carry q (value j.val false).testBit 14=phase j.val := by
      cases q <;> decide +revert +kernel
    have g := f ⟨k%12,by omega⟩ p
    simp only [value,small,phase,Ripple.wheel,Nat.mod_mod] at g
    exact g
  exact (Ripple.transition k).1 p

theorem sendBits (k : Nat) (b : Bool) (i : Nat) (l : i<extent b) :
    send (phase k) (value k b).testBit i=(value (k+1) b).testBit i := by
  cases b
  · have f (j : Fin 12) (r : Fin 14) :
        send (phase j.val) (value j.val false).testBit r.val=
          (value (j.val+1) false).testBit r.val := by
      decide +revert +kernel
    have g := f ⟨k%12,by omega⟩ ⟨i,l⟩
    simp only [value,small,phase,Ripple.wheel,Nat.mod_mod,show (k%12+1)%12=(k+1)%12 by omega] at g
    exact g
  exact (Ripple.transition k).2 ⟨i,l⟩

theorem shift (u : Tape) (p : Carry) (r : Nat) :
    drop (send p u) r=send (Shadow.Control.carry p u r) (drop u r) := by
  funext j
  rw [drop,send,Nat.add_assoc,Race.Guard.Stable.compose,send]

theorem step (k : Nat) (b : Bool) (s : Tape) (p : Carry) :
    drop (send p (Rec.concat (value k b).testBit (extent b) s)) (extent b)=
      send (phase k) s := by
  rw [shift,Rec.tail,sameCarry (x:=Rec.concat (value k b).testBit (extent b) s) (y:=(value k b).testBit) (l:=extent b) (fun _ l => if_pos l),reset]

theorem slide (k : Nat) (w : List Bool) (s : Tape) :
    send (phase k) (field k w s)=field (k+1) w (send (phase k) s) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [field,field,←ih]
    funext r
    by_cases h : r<extent b
    · rw [send,sameCarry (x:=Rec.concat (value k b).testBit (extent b) (field k w s))
        (y:=(value k b).testBit) (l:=r+1) (fun _ l => if_pos (by omega))]
      exact (sendBits k b r h).trans (if_pos h).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : extent b≤r)
    exact (congrFun (step k b _ _) j).trans (congrFun (Rec.tail _ _ _) j).symm

theorem tail (w : List Bool) (k : Nat) (s : Tape) : drop (field k w s) (width w)=s := by
  induction w with
  | nil => funext i;rw [drop,width,Nat.zero_add,field]
  | cons b w ih => rw [field,width,Rec.split,Rec.tail,ih]

theorem eat (k : Nat) (w : List Bool) (s : Tape) (p : Carry) (e : w≠[]) :
    drop (send p (field k w s)) (width w)=send (phase k) s := by
  cases w
  · contradiction
  rw [field,width,Rec.split,step,slide,tail]

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
