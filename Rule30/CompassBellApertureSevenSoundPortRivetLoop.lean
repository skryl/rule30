import Rule30.CompassBellApertureSevenSoundPortRivetEdit
import Rule30.CompassBellApertureSevenSoundPortRivetCode

/-! An infinite sequence of real high-high comparisons from one
fixed ultimately periodic preparation. One block of 26 ticks
renews both the western control and the eastern admission set. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

def high : Feed := fun _=>(true,true)
def base := board high []

theorem admitted : Stage base high := prepared _ _
theorem living (j : Nat) : Live high j := fun _ _=>rfl

theorem again (h : Stage x high) : Stage (run x 26) high := forward h rfl

theorem stable (j : Nat) : Stage (run base (26*j)) high := stageAt admitted (living j)

theorem active (j : Nat) :
    Pins (run base (26*j+24)) true true ∧ Verdict (run base (date j)) true true :=
  reading admitted (living j)

theorem clear (t : Nat) : Regular (run base t) t := forever admitted (fun _=>rfl) t

theorem sensitive (j : Nat) :
    Sound.alarmBit.fires (run (edit (run base (26*j+14))) 11) :=
  (changes admitted (living j)).2.mpr (clear _).2.2

def turn (z : Nat) := ((z >>> 1) &&& (2^25-1)) ||| ((z &&& 1) <<< 25)
def prior (u : Nat × Nat) := (turn u.1 ^^^ (u.1 ||| u.2),u.1)
def jump (z : Nat × Nat) : Nat → Nat × Nat
  | 0 => z
  | n+1 => prior (jump z n)

def init : Nat × Nat := (0x266bffe,2^24)
def track := jump init
def bits (z : Nat × Nat) (t : Nat) := (z.1.testBit (t%26),z.2.testBit (t%26))

theorem turnBit (z t : Nat) : (turn z).testBit (t%26)=z.testBit ((t+1)%26) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%26<25
  · simp [h,show ¬25≤t%26 by omega,show 1+t%26=(t+1)%26 by omega]
  simp [show t%26=25 by omega,show (t+1)%26=0 by omega]

theorem phase (i t : Nat) : side (wave high) i t=bits (track i) t := by
  induction i generalizing t with
  | zero =>
    simp only [side,wave,high,card,bits,track,jump,init,
      Bool.true_and,Nat.testBit_two_pow,eq_comm,if_true]
  | succ i ih =>
    simp only [side,ih,track,jump,bits,prior,Nat.testBit_xor,Nat.testBit_or,turnBit,
      Watched.Control.push,localRule]

theorem column (i : Nat) : base (-↑i)=(track i).1.testBit 0 := by
  rw [admitted.1,phase]
  rfl

theorem plus (i j : Nat) : jump (track i) j=track (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jump,ih];rfl

def anchor : Nat × Nat := (0x1800284,0x2fff8f7)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 9000 in
theorem arrives : track 4047=anchor := by decide +kernel

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 9000 in
theorem cycle : jump anchor 2444=anchor := by decide +kernel

theorem periodic (n : Nat) : track (4047+n+2444)=track (4047+n) := by
  rw [show 4047+n+2444=4047+2444+n by omega,←plus,←plus 4047 2444,arrives,cycle,
    ←plus 4047 n,arrives]

theorem wrapped (n : Nat) : track (4047+n%2444)=track (4047+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<2444
    · rw [Nat.mod_eq_of_lt l]
    have q := ih (n-2444) (by omega)
    rw [show (n-2444)%2444=n%2444 by omega] at q
    rw [q,←periodic (n-2444),show 4047+(n-2444)+2444=4047+n by omega]

def outside : Period := ⟨List.ofFn (fun i : Fin 2444=>(track (4047+i.val)).1.testBit 0),
  by rw [List.length_ofFn];decide⟩

theorem exterior (i : Nat) : outside.read i=base (-↑(4047+i:Nat)) := by
  simp only [outside,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    column,wrapped]

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
