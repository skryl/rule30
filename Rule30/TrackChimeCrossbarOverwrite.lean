import Rule30.TrackChimeCrossbarAlarm

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! Force the computed gate to either value, by changing
only that cell at tick eleven. The rest of the row remains
the ordinary orbit at the contact. -/

open Packet (Has evolve agree)
open Plan.Packed (join)
variable (m r : Nat) (a b z : Bool)

def overwrite := Crank.set (run (install m r a b) 11) (↑(J r)+27) z

theorem untouched : overwrite m r a b (a&&b)=run (install m r a b) 11 := by
  funext i
  rw [overwrite,Crank.set]
  split
  · subst i; exact (gate m r a b).symm
  rfl

def line : Nat :=
  0x30b398ecce7693b9c97e473f81f4e0610b9859cc76673b49dce4bf239fc0fa703085cc2ce63
def letters := 0x4440060aa9c7f2a+2^30*a.toNat+2^34*b.toNat
def block := join 1 300 line (letters a b)
def code := evolve (block a b) 11 ^^^ (if (a&&b)=z then 0 else 2^316)

private theorem rail_bits : ∀j : Fin 300,
    line.testBit j.val=Steer.base (↑j.val-300) := by decide +kernel

theorem window : Has (install m r a b) (↑(J r)-300) 600 (block a b) := by
  have side : Has (install m r a b) (↑(J r)-300) 300 line := by
    intro i hi
    rw [(ready m r a b).head.rail _ (by omega),Steer.wall,
      show (↑(J r):Int)-300+↑i-↑(J r)=↑i-300 by omega]
    exact rail_bits ⟨i,hi⟩
  apply side.append (m:=300)
  intro i hi
  rw [show (↑(J r):Int)-300+↑(300:Nat)+↑i=↑(J r)+↑i by omega]
  by_cases h : i<30
  · rw [←(ready m r a b).head.word _ h]
    exact (by decide +kernel : ∀x y,∀k : Fin 30,
      (letters x y).testBit k.val=Steer.Motor.cruise.testBit k.val) a b ⟨i,h⟩
  rw [show (↑(J r):Int)+↑i=↑(J r)+30+↑(i-30:Nat) by omega,readPatch]
  by_cases u : i<59
  · rw [List.getElem?_append_left (show i-30<(patch a b).length by change i-30<29;omega)]
    exact (by decide +kernel : ∀x y,∀k : Fin 59,30≤k.val →
      (letters x y).testBit k.val=((patch x y)[k.val-30]?).getD false) a b ⟨i,u⟩
        (Nat.le_of_not_lt h)
  rw [List.getElem?_append_right (show (patch a b).length≤i-30 by change 29≤i-30;omega),
    show (patch a b).length=29 by rfl,rest,List.append_assoc,
    List.getElem?_append_left (by rw [Z_length];omega),Z,List.getElem?_replicate,if_pos (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show letters a b<2^59 by cases a <;> cases b <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt u)))

theorem edited : Has (overwrite m r a b z) (↑(J r)-289) 578 (code a b z) := by
  have h := (window m r a b).after (m:=578) 11 (by decide)
  rw [show (↑(J r):Int)-300+↑(11:Nat)=↑(J r)-289 by omega] at h
  intro i l
  rw [code,Nat.testBit_xor,h _ l,overwrite,Crank.set]
  by_cases t : i=316
  · subst i
    rw [show (↑(J r):Int)-289+↑(316:Nat)=↑(J r)+27 by omega,gate,if_pos rfl]
    cases a <;> cases b <;> cases z <;> decide +kernel
  rw [if_neg (show (↑(J r):Int)-289+↑i≠↑(J r)+27 by omega)]
  split
  · simp
  rw [Nat.testBit_two_pow]
  simp [t,Ne.symm t]

end Rule30.TrackChime.Crossbar
