import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteHead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A one-bit instruction. A heartbeat of eight pulses reads the
gate and adds its enabled bit if the old carry is low. This
works at every count, including zero, with arbitrary further
western stock shared by the two gate settings.
-/

namespace Field.Write
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

theorem entry (hn : 2≤n) (h : Mark x n (register c)) (p : drop x n=slot d s) :
    Running x (n+152) (8+(plus d c).toNat) c := by
  change drop x n=Rec.concat (code d).testBit 34 (prefixTape suffix s) at p
  obtain ⟨w,m⟩ := Stage.unpack p
  obtain ⟨a,b⟩ := head (d:=d) hn h w
  have r : trace (steps x 24) (n+34) 24=stack 2 := a
  have t : drop (steps x 24) (n+34)=prefixTape suffix (fillTrace (stack 2) s) := by
    rw [Repeat.before,r,m,shiftStock]
  obtain ⟨g,y⟩ := packet (follow d c) (by omega) b t
  have l : n+34+width suffix=n+152 := by rw [Nat.add_assoc];rfl
  have e := Field.across (k:=2) a t
  rw [l] at g y e
  rw [show 8+(plus d c).toNat=2+(6+(plus d c).toNat) by omega]
  refine ⟨?_,?_⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*2),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from e,Nat.add_comm 2,←append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

theorem advance (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot d s) :
    Running (steps x 96) (n+152) (i+(plus d c).toNat) c ∧
    drop (steps x 96) (n+152)=fillTrace (stack 8) s := by
  have t : drop (steps x (12*i)) n=slot d (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,p,shift]
  have r := entry hn h.mark t
  have v := across h.pulses t
  have a : Running x (n+152) (i+(8+(plus d c).toNat)) c := by
    refine ⟨?_,?_⟩
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from r.pulses,show trace _ _ _=_ from v,Nat.add_comm i,←append_train]
    · rw [Nat.mul_add,steps_add]
      exact r.mark
  rw [show i+(8+(plus d c).toNat)=8+(i+(plus d c).toNat) by omega] at a
  have g : trace (steps x 96) (n+152) 96=stack 8 := a.pulses.split.1
  refine ⟨a.delay,?_⟩
  rw [Repeat.before,g,endStock p]

end Field.Write

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
