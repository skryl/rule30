import Rule30.DoubleRelayReelCarousel

/-!
After the last generated answer the strip reproduces its western field.
The two translated equal half-lines give eventual periodicity of the
original installation. For a finite replay an explicit cut suffices.
-/
namespace Rule30.DoubleRelay.Reel.Handoff
open Diagonal.Packets.Spatial
open ForwardLoom.Carousel (answer)
open HiddenTile.Holly (pack data entry)
set_option Elab.async false

def extent (d k : Nat) := 19*(answer d k+24)+24
def cut (d k n : Nat) : Int := -↑(extent d k+10*n)
def patch (v : Row) (d : Nat) (j : Int) (k n : Nat) : Row :=
  fun i => if i<cut d k n then false else board v d j k i

theorem span (d k : Nat) : (extent d k : Int)=time d k+offset d k := by
  unfold extent time offset
  omega

theorem rightBlank (v : Row) (d : Nat) (j : Int) (k : Nat) (i : Int) (l : 10≤i) :
    board v d j k i=false := by
  rw [board,launch,pack,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : data (entry (ForwardLoom.Carousel.bits false false false))<2^10)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem finite (v : Row) (d : Nat) (j : Int) (k n : Nat) (i : Int)
    (l : i<cut d k n ∨ 10≤i) : patch v d j k n i=false := by
  rw [patch]
  split
  · rfl
  exact rightBlank v d j k i (by omega)

theorem repeats (v : Row) (d : Nat) (j : Int) (k : Nat) :
    Repeats (board v d j k) (-1-↑(extent d k+10:Nat)) (2^(2*(time d k+6))) := by
  apply Determined.repeats
  apply determines (s:=time d k) (d:=10) (by decide) (by omega)
  intro i l
  let h := i+↑(extent d k)+10
  have a := ((joined v d j k).again 1).left h (by unfold h;omega)
  have b := (joined v d j k).left h (by unfold h;omega)
  rw [readAt] at a
  rw [coordinates] at b
  have r := a.trans b.symm
  have e := span d k
  rw [show h-offset d k-4*↑(1:Nat)=i+↑(time d k+6:Nat) by unfold h;omega,
      show h-offset d k=i+↑(10:Nat)+time d k by unfold h;omega] at r
  exact r

theorem exactCell (v : Row) (d : Nat) (j : Int) (k n m : Nat) (h : m≤n)
    (a : Int) (l : 0≤a) :
    run (patch v d j k n) (time d k+6*m) (a-offset d k-4*m)=
    run (board v d j k) (time d k+6*m) (a-offset d k-4*m) := by
  apply light_cone
  intro i lo _
  have s := span d k
  rw [patch,if_neg (by unfold cut;omega)]

theorem bounded (v : Row) (d : Nat) (j : Int) (k n m : Nat) (h : m≤n) :
    let y := run (patch v d j k n) (time d k+6*m)
    let a := offset d k+4*(m:Int)
    (y (8-a),y (9-a),y (10-a))=Three.states (rawState v d (j+↑k)) m := by
  dsimp only
  rw [← Int.sub_sub,← Int.sub_sub,← Int.sub_sub,exactCell _ _ _ _ _ _ h 8 (by decide),
    exactCell _ _ _ _ _ _ h 9 (by decide),exactCell _ _ _ _ _ _ h 10 (by decide)]
  simpa only [Int.sub_sub] using sweep v d j k m

end Rule30.DoubleRelay.Reel.Handoff
