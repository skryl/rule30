import Rule30.HiddenFollowRefireStation

/-!
The extra input is an independently selected period-17 segment.
The entire 298-cell segment is in the same stored phase when
either of the two naturally occurring pulse times is reached.
-/
namespace Rule30.HiddenFollow.Loop.Refire.Station
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open Gate (pivot)
set_option exponentiation.threshold 400

def mask := plate false ^^^ plate true

def cycle (c : Bool) : Nat → Nat
  | 0 => plate c
  | t+1 => tick (2^298*(clock false (50+t)%4)+cycle c t)%2^298

theorem cycles : ∀ c, cycle c 17=plate c ∧
    ∀ t : Fin 17, cycle c t.val%4=clock false (49+t.val)%4 := by decide +kernel

theorem period (c : Bool) (t : Nat) : cycle c (17+t)=cycle c t := by
  induction t with
  | zero => exact (cycles c).1
  | succ t ih =>
    have e : clock false (50+(17+t))=clock false (50+t) := by
      rw [clock,clock,show (50+(17+t))%17=(50+t)%17 by omega]
    rw [←Nat.add_assoc,cycle,ih,e,cycle]

set_option maxRecDepth 4096 in
theorem waiting_check : ∀ a b c,
    play (packet a b c) (222+17*(a || b).toNat)%2^298=cycle c 1 := by decide +kernel

variable {x : Row} {a b c : Bool}

theorem stored (h : East x (-544) (packet a b c)) :
    Strip (frame x (222+17*(a || b).toNat)) (-544) 298 (cycle c 1) := by
  rw [←waiting_check a b c]
  exact (h.track _).strip 298

theorem control (h : East x (-544) (packet a b c)) (i : Int) (l : -544≤i) :
    x i=if i=13 then a else if i= -133 then b else
      if i< -246 then (plate false).testBit (i+544).toNat ^^ (c && mask.testBit (i+544).toNat)
      else pivot.row false false (fun _ => false) i := by
  by_cases e : i< -246
  · have s := h (i+544).toNat
    rw [show (-544:Int)+↑(i+544).toNat=i by omega,packet,
      Nat.testBit_two_pow_mul_add _ (fit c).1,if_pos (by omega)] at s
    rw [s,if_neg (by omega),if_neg (by omega),if_pos e,mask,Nat.testBit_xor]
    cases c <;> simp
  have z := upper h (i+246).toNat
  have u := pivot.placed a b (fun _ => false) (i+246).toNat
  rw [show (-246:Int)+↑(i+246).toNat=i by omega] at z
  rw [show pivot.origin= -246 by decide,show (-246:Int)+↑(i+246).toNat=i by omega] at u
  rw [z,←u,Gate.controls,show pivot.origin+↑pivot.input= -133 by decide,if_neg e]

theorem second_after (h : East x (-544) (packet a b c)) (d : Bool) :
    Pulse (put (run x 155) 0 d) (-91) (67+17*d.toNat) 205 := by
  have u := (upper h).intervene 155 91 d (by decide)
  exact u.pulse (Pivot.verified a b d)

end Rule30.HiddenFollow.Loop.Refire.Station
