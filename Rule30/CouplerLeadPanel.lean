import Rule30.CouplerLeadResult
import Rule30.Packet

/-! A two-input panel generates all three late warning words
after one genuine return. The fourth branch reuses the gate. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}
open Packet (Has evolve)
open Plan.Packed (join)

def seed (u v : Bool) := 0x95a+32*u.toNat+32768*v.toNat
def image (u v : Bool) :=
  0xfe+256*(!u).toNat+512*u.toNat+1024*(u ^^ v).toNat
def Panel (x : Row) (a : Int) (u v : Bool) := Base x a 2 ∧ word x a 22=seed u v

variable {u v : Bool}

theorem Panel.start (h : Panel x a u v) : Ready x a := by
  apply Wicket.ready h.1
  rw [←Port.shrink x a 22 4 (by decide),h.2]
  cases u <;> cases v <;> decide +kernel

theorem Panel.pins (h : Panel x a u v) : x (a+5)=u ∧ x (a+15)=v := by
  have l := word_bit x a (show 5<22 by decide)
  have r := word_bit x a (show 15<22 by decide)
  rw [h.2] at l r
  rw [←show (seed u v).testBit 5=x (a+5) from l,←show (seed u v).testBit 15=x (a+15) from r]
  cases u <;> cases v <;> decide +kernel

theorem Panel.forms (h : Panel x a u v) : word (run x 11) a 11=image u v := by
  have l : Has x (a-11) 11 1569 := by
    have z : ∀j : Fin 11,(1569:Nat).testBit j.val=bit (-9+↑j.val) := by decide +kernel
    intro j e
    rw [z ⟨j,e⟩,h.1 _ (by omega)];dsimp only;congr 1;omega
  have r : Has x (a-11+↑(11:Nat)) 22 (seed u v) := by
    rw [show a-11+↑(11:Nat)=a by omega,←h.2]
    exact fun _ b => word_bit _ _ b
  have z : ∀u v : Bool,image u v<2^11 ∧ ∀j : Fin 11,
      (evolve (join 1 11 1569 (seed u v)) 11).testBit j.val=(image u v).testBit j.val :=
    by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : j<11
  · have g := (l.append r).after (m:=11) 11 (by decide) j e
    rw [show a-11+↑(11:Nat)=a by omega] at g
    rw [word_bit _ _ e,←g]
    exact (z u v).2 ⟨j,e⟩
  have s := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) s),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (z u v).1 s)]

theorem Panel.stored (h : Panel x a u v) :
    run x 11 (a+8)=(!u) ∧ run x 11 (a+9)=u ∧ run x 11 (a+10)=(u ^^ v) := by
  have z : ∀u v : Bool,(image u v).testBit 8=(!u) ∧
      (image u v).testBit 9=u ∧ (image u v).testBit 10=(u ^^ v) := by decide +kernel
  have y := z u v
  rw [←h.forms,word_bit _ _ (show 8<11 by decide),word_bit _ _ (show 9<11 by decide),
    word_bit _ _ (show 10<11 by decide)] at y
  exact y

theorem Panel.waits (h : Panel x a u v) : ∀j<2,¬Low x a j := by
  have z : ∀u v : Bool,(seed u v).testBit 3=true ∧ (image u v).testBit 3=true :=
    by decide +kernel
  have l := z u v
  rw [←h.2,←h.forms,word_bit _ _ (show 3<22 by decide),word_bit _ _ (show 3<11 by decide)] at l
  intro j b
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact fun d => Bool.false_ne_true ((show x (a+3)=false from d).symm.trans l.1)
  exact fun d => Bool.false_ne_true ((show run x 11 (a+3)=false from d).symm.trans l.2)

theorem Panel.fires (h : Panel x a u v) : FirstLow x a 2 ↔ (u || !v)=true := by
  rw [FirstLow,and_iff_left h.waits,warning h.start (k:=0) h.waits,Warning]
  change late (word (run x 11) a 11) ↔ _
  rw [h.forms]
  cases u <;> cases v <;> decide +kernel

end Rule30.Coupler.Wicket.Lead
