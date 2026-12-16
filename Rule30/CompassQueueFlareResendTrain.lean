import Rule30.CompassQueueFlareResendThird
import Rule30.CompassQueueBinaryPath
import Rule30.WatchHeadCanalNeedleReject

/-! After the gate opens, one six-cell packet can reach the receiver
in exactly two clock phases before an alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

/-- Six adjacent cells, 111101 from west to east. -/
def packet (x : Row) (a : Int) := word x (a+8) 6=47

private def set (v : List Nat) := v.foldl (fun z j => z ||| (1 <<< j)) 0

def band : Nat → Nat
  | 0 => set [34, 98, 162, 226, 290, 354, 418, 482, 546, 610, 674, 738, 802, 866, 930, 994]
  | 1 => set [54, 118, 182, 310, 438, 502, 566, 630, 694, 822, 886, 950, 1014]
  | 2 => set [19, 83, 147, 275, 403, 467, 531, 595, 659, 851, 915, 979]
  | 3 => set [60, 92, 220, 252, 348, 444, 508, 572, 604, 732, 764, 828, 956, 988, 1020]
  | 4 => set [6, 70, 134, 198, 262, 326, 454, 518, 582, 646, 710, 774, 838, 966]
  | 5 => set [10, 106, 234, 362, 394, 458, 522, 618, 714, 746, 778, 874, 906, 970, 1002]
  | 6 => set [26, 42, 122, 170, 218, 298, 410, 538, 554, 634, 682, 730, 794, 810, 938]
  | 7 => set [42, 106, 138, 170, 234, 330, 426, 490, 554, 586, 618, 650, 682, 746, 810, 842, 874, 906, 938, 1002]
  | 8 => set [43, 107, 171, 219, 299, 379, 427, 475, 491, 555, 619, 683, 731, 811, 875, 891, 939, 987, 1019]
  | 9 => set [9, 41, 73, 105, 169, 265, 297, 329, 425, 489, 553, 585, 617, 681, 777, 841, 873, 937, 1001]
  | 10 => set [30, 46, 110, 174, 254, 302, 382, 414, 430, 494, 542, 558, 622, 686, 766, 878, 894, 926, 942, 1006, 1022]
  | _ => 0

set_option maxHeartbeats 3500000 in
private theorem advance : ∀ k : Fin 10,
    Fixed 10 (403+39*↑k.val) (band k.val) (band (k.val+1)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem start : ∀ v : Fin 2048,(Port.hold 9).testBit v.val=true →
    v.val.testBit 4=false → v.val.testBit 5=true →
    (band 0).testBit (v.val%1024)=true := by decide +kernel

private theorem periods : ∀ k : Fin 11,∀ j : Fin 8,
    ((band k.val).testBit (376+j.val)=true ∨
      (band k.val).testBit (888+j.val)=true) → k.val=8 ∨ k.val=10 := by decide +kernel

theorem window (h : Rest x a) (g : opened x a j)
    (e : ∀ i≤j,¬doubleLow x a i) (l : k≤10) :
    Band (run x (11*j+9+k)) (a+5) (403+39*↑k) 10 (band k) := by
  induction k with
  | zero =>
    have u := Port.resting (j:=j) h (h.quiet.mpr (fun i b => e i (by omega)))
    have q := u.mid 9 (by decide)
    let y := run x (11*j+9)
    have v : Band y (a+5) 403 11 (Port.hold 9) := by unfold y;rw [run_add];exact q
    have z := start ⟨word y (a+5) 11,short ..⟩ v.2
    dsimp only at z
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),
      show a+5+↑(4:Nat)=a+9 by omega,show a+5+↑(5:Nat)=a+10 by omega,
      Port.shrink y (a+5) 11 10 (by decide)] at z
    have d : y (a+10)=true := by
      cases p : y (a+10) with
      | true => rfl
      | false => exact False.elim (e j (by omega) ⟨g,p⟩)
    exact ⟨v.1,z g d⟩
  | succ k ih =>
    have b := (ih (by omega)).next (fixed (by decide) (advance ⟨k,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (403:Int)+39*↑k+39=403+39*↑(k+1:Nat) by omega] at b
    exact b

theorem recognizes (h : Band x (a+5) (403+39*↑k) 10 (band k)) (l : k≤10)
    (p : packet x a) : k=8 ∨ k=10 := by
  let z := word x (a+5) 10
  have b : z<1024 := short ..
  have r : z/8%64=47 := by
    rw [show z/8=z/2/2/2 by omega]
    unfold z
    rw [tail,tail,tail,crop,show a+5+1+1+1=a+8 by omega]
    exact p
  have u : (band k).testBit z=true := h.2
  rcases show z=376+z%8 ∨ z=888+z%8 by omega with v|v
  · exact periods ⟨k,by omega⟩ ⟨z%8,by omega⟩ (.inl (v ▸ u : (band k).testBit (376+z%8)=true))
  exact periods ⟨k,by omega⟩ ⟨z%8,by omega⟩ (.inr (v ▸ u : (band k).testBit (888+z%8)=true))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
