import Rule30.FlareBeamSignal

/-! A station reads a single raw cell with no constraints on any site
to its east. The nine sites just before the cell are 011011110.
We give reachable masks, indexed by ten-bit words in low-site-first
order. The transition test covers both unknown eastern continuations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

def delay (b : Bool) := if b then 16 else 8

def mask : Bool → Nat → Nat
  | false, 0 => (1 <<< 246)
  | false, 1 => (1 <<< 275) ||| (1 <<< 787)
  | false, 2 => (1 <<< 444) ||| (1 <<< 956)
  | false, 3 => (1 <<< 135) ||| (1 <<< 647)
  | false, 4 => (1 <<< 457) ||| (1 <<< 713) ||| (1 <<< 969)
  | false, 5 => (1 <<< 126) ||| (1 <<< 638)
  | false, 6 => (1 <<< 130) ||| (1 <<< 642) ||| (1 <<< 898)
  | false, 7 => (1 <<< 198) ||| (1 <<< 454) ||| (1 <<< 710) ||| (1 <<< 966)
  | false, 8 => (1 <<< 106) ||| (1 <<< 362) ||| (1 <<< 618) ||| (1 <<< 874)
  | true, 0 => (1 <<< 758)
  | true, 1 => (1 <<< 531)
  | true, 2 => (1 <<< 828)
  | true, 3 => (1 <<< 455)
  | true, 4 => (1 <<< 105) ||| (1 <<< 617)
  | true, 5 => (1 <<< 174) ||| (1 <<< 686) ||| (1 <<< 942)
  | true, 6 => (1 <<< 162) ||| (1 <<< 418) ||| (1 <<< 674) ||| (1 <<< 930)
  | true, 7 => (1 <<< 182) ||| (1 <<< 438) ||| (1 <<< 694) ||| (1 <<< 950)
  | true, 8 => (1 <<< 146) ||| (1 <<< 402) ||| (1 <<< 658) ||| (1 <<< 914)
  | true, 9 => (1 <<< 255) ||| (1 <<< 511) ||| (1 <<< 767) ||| (1 <<< 1023)
  | true, 10 => (1 <<< 1) ||| (1 <<< 257) ||| (1 <<< 513) ||| (1 <<< 769)
  | true, 11 => (1 <<< 2) ||| (1 <<< 386) ||| (1 <<< 514) ||| (1 <<< 770) ||| (1 <<< 898)
  | true, 12 => (1 <<< 7) ||| (1 <<< 199) ||| (1 <<< 391) ||| (1 <<< 519) ||| (1 <<< 711) ||| (1 <<< 775)
  | true, 13 => (1 <<< 8) ||| (1 <<< 200) ||| (1 <<< 360) ||| (1 <<< 392) ||| (1 <<< 520) ||| (1 <<< 616) ||| (1 <<< 712) ||| (1 <<< 776) ||| (1 <<< 872)
  | true, 14 => (1 <<< 29) ||| (1 <<< 221) ||| (1 <<< 301) ||| (1 <<< 381) ||| (1 <<< 413) ||| (1 <<< 541) ||| (1 <<< 637) ||| (1 <<< 733) ||| (1 <<< 797) ||| (1 <<< 813) ||| (1 <<< 893) ||| (1 <<< 941)
  | true, 15 => (1 <<< 37) ||| (1 <<< 165) ||| (1 <<< 229) ||| (1 <<< 261) ||| (1 <<< 325) ||| (1 <<< 421) ||| (1 <<< 485) ||| (1 <<< 549) ||| (1 <<< 581) ||| (1 <<< 741) ||| (1 <<< 773) ||| (1 <<< 805) ||| (1 <<< 837) ||| (1 <<< 901) ||| (1 <<< 997)
  | true, 16 => (1 <<< 60) ||| (1 <<< 124) ||| (1 <<< 188) ||| (1 <<< 204) ||| (1 <<< 316) ||| (1 <<< 364) ||| (1 <<< 396) ||| (1 <<< 444) ||| (1 <<< 508) ||| (1 <<< 572) ||| (1 <<< 636) ||| (1 <<< 700) ||| (1 <<< 828) ||| (1 <<< 876) ||| (1 <<< 892) ||| (1 <<< 908) ||| (1 <<< 956) ||| (1 <<< 1004)
  | _, _ => 0

set_option maxHeartbeats 5000000 in
private theorem checked : ∀b : Bool,∀j : Fin (delay b),
    Fixed 10 (83+39*↑j.val) (mask b j.val) (mask b (j.val+1)) := by
  decide +kernel

/-- The fixed nine-bit template ends just before the incoming site a. -/
def Port (x : Row) (a : Int) :=
  Base x (a-9) 83 ∧ wrd x (a-9) 9=246

theorem beginAt (g : Port x a) :
    Band x (a-9) 83 10 (mask (x a) 0) := by
  have d := word_bit x (a-9) (show 9<10 by decide)
  rw [show a-9+↑(9:Nat)=a by omega] at d
  have p : wrd x (a-9) 10%512=246 := (crop _ _ 9).trans g.2
  have z : ∀i : Fin 1024,i.val%512=246 →
      (mask (i.val.testBit 9) 0).testBit i.val=true := by decide +kernel
  refine ⟨g.1,?_⟩
  rw [←d]
  exact z ⟨_,short x (a-9) 10⟩ p

theorem follow (g : Port x a) (h : x a=b) (e : t≤delay b) :
    Band (run x t) (a-9) (83+39*↑t) 10 (mask b t) := by
  induction t with
  | zero =>
    have z := beginAt g
    rw [h] at z
    exact z
  | succ t ih =>
    have f := (ih (by omega)).next (fixed (by decide) (checked b ⟨t,by omega⟩))
    dsimp only at f
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero] at f
    apply f.phase
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
