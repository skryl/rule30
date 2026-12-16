import Rule30.QueueDialWeftLayout

/-! A single width-only delay exceeds every authentic marker launch. On a true write it leaves more than a thousand units before the next launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000


variable (u : Pairs)

theorem typeAt : tape u (index u)=sameBits u::(tape u (index u)).tail ∧
    (tape u (index u)).length≤Lace.Mark.width u.length := by
  obtain ⟨v,h⟩ := Lace.Mark.head u
  have a : tape u (index u)=sameBits u::v := h
  have m : (tape u (index u)).length≤Lace.Mark.width u.length :=
    (Lace.Mark.matchesAt u 0).bound
  exact ⟨by rw [a];rfl,m⟩

theorem startBound : age 0 (Lace.Mark.input u)≤2^index u := by
  have h := (Depth.bounds 0 (Lace.Mark.input u)).2
  rw [Nat.zero_add] at h
  have b : 2^((Lace.Mark.input u).length+3)≤2^index u :=
    Nat.pow_le_pow_right (by decide) (by rw [length];unfold index Lace.Mark.index;omega)
  rw [Nat.pow_add,show 2^3=8 by decide] at b
  omega

theorem opened : visit u (index u)<delay u := by
  have h := (Binary.bounds (tape u (index u))).2
  rw [Nat.pow_succ] at h
  have y : 2^(tape u (index u)).length≤size u := Nat.pow_le_pow_right (by decide) (typeAt u).2
  have a : 2*Binary.body (tape u (index u))+5<143*blocks u := by unfold blocks;omega
  have b := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos (index u))
  rw [exactDate,age,delay,cycles,unit,Nat.mul_assoc (pace u),Nat.mul_left_comm 143 (pace u),
    Nat.mul_left_comm 143 (2^index u)]
  apply Nat.mul_lt_mul_of_pos_left _ (large u).1
  omega

theorem afterHigh (h : sameBits u=true) :
    2^index u*(4*size u+2054)≤age (rank u) (tape u (rank u)) := by
  obtain ⟨v,a,b⟩ := Lace.Mark.writing u
  change tape u (index u)=sameBits u::v at a
  change tape u (rank u)=_ at b
  rw [h] at a
  rw [if_pos h] at b
  have e : (tape u (index u)).length=Lace.Mark.width u.length :=
    Lace.Mark.exactWidth u ((Lace.Mark.agrees u).mp h)
  have r : size u+2^(20*u.length+10)≤Binary.body (tape u (index u)) :=
    Lace.Mark.reserve u ((Lace.Mark.agrees u).mp h)
  have l : 2^10≤2^(20*u.length+10) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2^10=1024 by decide] at l
  rw [a,List.length_cons] at e
  rw [a,Binary.body,Bool.toNat_true] at r
  rw [b,rank,age,Nat.pow_succ, Nat.mul_assoc,Binary.appended]
  apply Nat.mul_le_mul_left
  rw [show Binary.body [false]=1 from rfl]
  unfold size at *
  rw [←e,Nat.pow_succ]
  rw [←e,Nat.pow_succ] at r
  omega

theorem room (h : sameBits u=true) :
    delay u+1000*unit u<visit u (rank u) := by
  have e : 143*blocks u+1000+1<4*size u+2054 := by unfold blocks;omega
  have a := Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos (index u))
  rw [Nat.mul_add,Nat.mul_one] at a
  have f := afterHigh u h
  have g := startBound u
  rw [delay,cycles,unit,exactDate,Nat.mul_assoc (pace u),Nat.mul_left_comm 143 (pace u),
    Nat.mul_left_comm 1000 (pace u),←Nat.mul_add,Nat.mul_left_comm 143 (2^index u),
    Nat.mul_comm 1000,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ (large u).1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
