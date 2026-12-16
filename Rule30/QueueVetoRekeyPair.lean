import Rule30.QueueVetoRekeyResult
import Rule30.PentaMatchBoot

/-! No moving date or address distinguishes these generated outcomes.
Two prior masks sit strictly beyond the selected rank, and both
appointments still work on arbitrary rekeyings of those rays. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Pair
open Penta.Match (q input)
open Boot (seed)
set_option maxRecDepth 22000

def program : CTS.Program where
  size := 4
  positive := by decide
  rules i := if i.val=0 then [false,true,false,false]
    else if i.val=1 then [false,false,false,true] else []

def initial (b : Bool) := CTS.initial program (input b)
def tape (b : Bool) := line program (input b)

theorem loop (n : Nat) :
    iterateSource CTS.next (initial true) (n+6)=iterateSource CTS.next (initial true) (n+2) :=
  rfl

theorem live : ∀n, ¬CTS.halted (iterateSource CTS.next (initial true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | 2 => by intro h;cases h
  | 3 => by intro h;cases h
  | 4 => by intro h;cases h
  | 5 => by intro h;cases h
  | n+6 => by rw [loop]; exact live (n+2)

theorem halts (b : Bool) : Halts CTS.next CTS.halted (initial b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨6,rfl⟩ rfl
  exact iff_of_false (fun ⟨n,h⟩ => live n h) (by decide)

theorem born (b : Bool) :
    tape b 2=[false,!b,false,b] ∧ tape b 3=[!b,false,b] ∧
    tape b 2=HiddenTile.Ivy.Fifo.table program b.toNat := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem active (b : Bool) : line program (input b) 3≠[] := by
  change tape b 3≠[]
  rw [(born b).2.1];simp

theorem number (b : Bool) (M : Key) (a : M 3=b) :
    readAt (face 2 3 M (tape b 3))%period 3=987 := by
  rw [(born b).2.1,readAt,(parse 2 3 M _ (by simp)).1]
  change (3+8*(3+8*(7+8*((if (!b)=M 3 then 6 else 4)+
    8*paint 0 (drop M 4) [false,b])))+512)%2048=987
  rw [a,if_neg (by cases b <;> decide)]
  omega

theorem residueEq (b : Bool) :
    residue program q (input b) (seed q (input b)) 3=987 := by
  have h := (certified program q (input b) (Boot.known _ _) 3
    (earlier_live _ _ _ (active b))).2
  rw [residue,h]
  apply number
  rw [Penta.Match.Boot.fitted]
  exact Penta.Match.Boot.masks b 3

theorem clock : 2∣q.P := by rw [Penta.Match.stepSize];decide

def installed (b : Bool) (r : Nat) := station program q (input b) 3 r
def contact (r : Nat) := q.P*choose program 3 r 987+1
def siteAt (r : Nat) := Penta.Chorus.place (horizon program q 3 r) (contact r)+279

theorem common (b : Bool) (r : Nat) :
    whenRaw program q (input b) (seed q (input b)) 3 r=contact r := by
  rw [whenRaw,pick,residueEq];rfl

theorem raw (b : Bool) (r : Nat) :
    run (installed b r) (contact r) (siteAt r)=(!b) := by
  have z := fired program q (input b) _ 3 r clock (Boot.known _ _) (active b)
  rw [boundary,common] at z
  change (_ ↔ (tape b 3).head?=some true) at z
  rw [(born b).2.1] at z
  exact Bool.eq_iff_iff.mpr (z.trans (by simp))

theorem report (b : Bool) (r : Nat) (dense : Bool) :
    Chorus.reports (installed b r) dense ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [halts,installed,station,detection program q _ _ _ r clock (Boot.known _ _) (active b)]
  change ((tape b 3).head?=some true ↔ b=false)
  rw [(born b).2.1];simp

theorem noAddress (r : Nat) (f : Nat → Int → Bool) :
    ¬∀b,f (contact r) (siteAt r)=run (installed b r) (contact r) (siteAt r) := by
  intro h
  have u := h false
  have v := h true
  rw [raw] at u v
  rw [u] at v
  contradiction

end Pair

end Rule30.QueueVeto.Rekey
