import Rule30.DoubleRelayBobbinTrackSoloFenceWall

/-! The ten-tick signal propagates backwards through a certified texture. Every nonzero residue modulo 31 substitutes a column with at least two lows. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Fence

/-- Little-endian vertical words at successive sites, starting at the
observer and moving west. Every 31 sites the phase advances by two. -/
def ink : Nat → Nat
  | 0 => 511
  | 1 => 768
  | 2 => 639
  | 3 => 64
  | 4 => 607
  | 5 => 368
  | 6 => 967
  | 7 => 20
  | 8 => 989
  | 9 => 51
  | 10 => 486
  | 11 => 260
  | 12 => 356
  | 13 => 470
  | 14 => 285
  | 15 => 849
  | 16 => 245
  | 17 => 399
  | 18 => 824
  | 19 => 547
  | 20 => 42
  | 21 => 574
  | 22 => 801
  | 23 => 175
  | 24 => 504
  | 25 => 259
  | 26 => 890
  | 27 => 710
  | 28 => 669
  | 29 => 401
  | 30 => 341
  | _ => 0

def strip (d t : Nat) := (ink (d%31)).testBit ((t+2*(d/31))%10)

private theorem norm (d n t s : Nat) :
    strip (d+n) (t+s)=strip (d%31+n) ((t+2*(d/31))%10+s) := by
  unfold strip
  congr 1
  · congr 1;omega
  omega

private theorem first_two (t : Nat) :
    strip 0 t=flash t ∧ strip 1 t=decide (8≤t%10) := by
  have a : ∀r : Fin 10,
      (511:Nat).testBit r.val=decide (r.val≠9) ∧
      (768:Nat).testBit r.val=decide (8≤r.val) := by decide +kernel
  exact a ⟨t%10,by omega⟩

set_option maxHeartbeats 3000000 in
private theorem western (d t : Nat) :
    strip (d+2) t=(strip (d+1) (t+1) ^^ (strip (d+1) t || strip d t)) := by
  have a : ∀j : Fin 31,∀r : Fin 10,
      strip (j.val+2) (r.val+0)=(strip (j.val+1) (r.val+1) ^^
        (strip (j.val+1) (r.val+0) || strip (j.val+0) (r.val+0))) := by decide +kernel
  change strip (d+2) (t+0)=(strip (d+1) (t+1) ^^
    (strip (d+1) (t+0) || strip (d+0) (t+0)))
  rw [norm d 2 t 0,norm d 1 t 1,norm d 1 t 0,norm d 0 t 0]
  exact a ⟨_,by omega⟩ ⟨_,by omega⟩

theorem texture {x : Row} {T : Nat} (h : ∀t<T+10,run x t 0=flash t) (d t : Nat)
    (l : t+d<T+10) : run x t (-↑d)=strip d t := by
  match d with
  | 0 => rw [Int.natCast_zero,Int.neg_zero,h t l,(first_two t).1]
  | 1 => rw [Int.natCast_one,one h _ l,(first_two t).2]
  | d+2 =>
    have a := texture h (d+1) (t+1) (by omega)
    rw [run,Rule30.step,show -(↑(d+1:Nat):Int)-1= -↑(d+2:Nat) by omega,
      show -(↑(d+1:Nat):Int)+1= -↑d by omega,localRule,texture h (d+1) t (by omega),
      texture h d t (by omega)] at a
    rw [western,←a,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private def low : Nat → Fin 10 × Fin 10
  | 0 => (9,0)
  | 1 => (0,1)
  | 2 => (7,8)
  | 3 => (0,1)
  | 4 => (5,7)
  | 5 => (0,1)
  | 6 => (3,4)
  | 7 => (0,1)
  | 8 => (1,5)
  | 9 => (2,3)
  | 10 => (0,3)
  | 11 => (0,1)
  | 12 => (0,1)
  | 13 => (0,3)
  | 14 => (1,5)
  | 15 => (1,2)
  | 16 => (1,3)
  | 17 => (4,5)
  | 18 => (0,1)
  | 19 => (2,3)
  | 20 => (0,2)
  | 21 => (0,6)
  | 22 => (1,2)
  | 23 => (4,6)
  | 24 => (0,1)
  | 25 => (2,3)
  | 26 => (0,2)
  | 27 => (0,3)
  | 28 => (1,5)
  | 29 => (1,2)
  | 30 => (1,3)
  | _ => (0,0)

set_option maxHeartbeats 1000000 in
theorem distinguishes {d : Nat} (h : d%31≠0) (T : Nat) :
    ¬∀t<10,strip d t=flash (t+T) := by
  have miss : ∀j : Fin 31, j.val≠0 →
      let (a,b) := low j.val
      a≠b ∧ (ink j.val).testBit a.val=false ∧ (ink j.val).testBit b.val=false := by decide +kernel
  let a := (low (d%31)).1
  let b := (low (d%31)).2
  obtain ⟨k,r,s⟩ : a≠b ∧ (ink (d%31)).testBit a.val=false ∧
    (ink (d%31)).testBit b.val=false := miss ⟨d%31,by omega⟩ h
  intro z
  have m (v : Fin 10) (w : (ink (d%31)).testBit v.val=false) :
      (v.val+T+10-(2*(d/31))%10)%10=9 := by
    let t := (v.val+10-(2*(d/31))%10)%10
    have q := z t (by unfold t;omega)
    rw [strip,flash,show (t+2*(d/31))%10=v.val by unfold t;omega,w] at q
    simp at q
    unfold t at q
    omega
  have p := m a r
  have q := m b s
  exact k (Fin.ext (by omega))

end Fence

end Rule30.DoubleRelay.Bobbin.Track.Solo
