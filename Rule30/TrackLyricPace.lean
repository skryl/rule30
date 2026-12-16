import Rule30.TrackLyricSender
import Rule30.TrackLyricSlew

/-! No background pulses or growing rank multipliers. Request one
slot per command, at a date between thirteen and fourteen times the
Walker age in slot units, plus a constant. The west tests a fixed
phase. Requests may overlap in flight. -/
namespace Rule30.TrackLyric.Sender
open Rotor.Front.Pair.Compass
open Queue (body)
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (blockTime Ongoing)
open TrackChorus (A)
set_option Elab.async false
set_option maxHeartbeats 550000

def target (a : Nat) := 14*a+5-7*(normalized a/2^32)

theorem limits (a : Nat) : 13*a+5≤target a ∧ target a≤14*a+5 := by
  have := bounded a
  unfold target
  omega

theorem shape (a : Nat) : target a=Slew.stamp (a-normalized a/2^32) (normalized a) := by
  have := bounded a
  unfold target Slew.stamp
  omega

theorem qualifies (j : Nat) (w : Word) :
    target (Queue.launch j w)%14=5 ↔ w.length≤10 := by
  rw [shape,value,Slew.admitted]

theorem shiftBound {n m u d : Nat} (p : 0<d) (q : n=d*u) (h : n≤m) :
    m/d+n≤u+m := by
  have b := Nat.add_mul_div_left (m-n) u p
  rw [←q,Nat.sub_add_cancel h] at b
  have := Nat.div_le_self (m-n) d
  omega

variable (P : CTS.Program) (u : Word)

theorem pace (k : Nat) :
    A P u k<A P u (k+1) ∧
    normalized (A P u (k+1))+A P u k≤normalized (A P u k)+A P u (k+1) := by
  have z := Nat.two_pow_pos (3*k)
  have b := TrackChorus.growth P u k
  have d : A P u k<A P u (k+1) := by omega
  have f := shiftBound z (Queue.formula (3*k) (line P u k)) (Nat.le_of_lt d)
  have t := Nat.div_le_div_left (a:=A P u (k+1))
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3*k≤3*(k+1))) z
  refine ⟨d,?_⟩
  have h : normalized (A P u (k+1))=A P u (k+1)/2^(3*(k+1)) := by
    rw [normalized,A,phase]
  have e : normalized (A P u k)=body (line P u k)+1 := value _ _
  change A P u (k+1)/2^(3*k)+A P u k≤_ at f
  rw [h,e]
  omega

theorem ordered (k : Nat) :
    sampleAt (A P u k)<sampleAt (A P u (k+1)) ∧
    target (A P u k)<target (A P u (k+1)) := by
  obtain ⟨a,b⟩ := pace P u k
  have v := bounded (A P u k)
  have w := bounded (A P u (k+1))
  unfold target sampleAt blockTime
  omega

theorem initialSize (w : Word) : w.length≤body w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih => rw [Queue.body,List.length_cons];omega

theorem lower (k : Nat) : u.length+k+1≤A P u k := by
  induction k with
  | zero =>
    change u.length+0+1≤Queue.launch 0 u
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul]
    have := initialSize u
    omega
  | succ k ih => have := (pace P u k).1;omega

/-- Both pickup sites are in the forward cone of the moving sample.
This necessary timing check does not prove physical transmission. -/
theorem cone (k : Nat) :
    let a := A P u k
    let t := sampleAt a
    let j := (13: Int)+2*u.length+t
    let s := blockTime*target a
    t+(j-168).natAbs≤s+69108 ∧ t+(j-165).natAbs≤s+69116 := by
  have h := lower P u k
  have g := limits (A P u k)
  dsimp only
  unfold sampleAt blockTime
  omega

variable {P u} {x : Row} {b : Int} (q : Ongoing P u) (g : Edge.Start x b)

include q g in
theorem seen (k n : Nat) :
    (target (cursor P x b (body u+1) k)+14*n)%14=5 ↔ (line P u k).length≤10 := by
  rw [accurate q g,Nat.add_mul_mod_self_left,A,qualifies]

end Rule30.TrackLyric.Sender
