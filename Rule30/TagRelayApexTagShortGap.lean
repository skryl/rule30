import Rule30.TagRelayApexTagShortFlight

/-! The last 3,105 candidate starts include the ten samples before the nonperiodic part and all words crossing into the next turn. Both landing choices exclude all of them. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

private def clear (b : Bool) : Nat → Bool
  | 0 => true
  | k+1 => decide (¬∀j : Fin 11,
      passage b (14275+k+j.val)=(0x539:Nat).testBit j.val) && clear b k

private theorem clean {b : Bool} {a k : Nat} (h : clear b a=true) (l : k<a) :
    ¬∀j : Fin 11,passage b (14275+k+j.val)=(0x539:Nat).testBit j.val := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [clear,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : k=a
    · rw [e];exact h.1
    exact ih h.2 (by omega)

private theorem allClear (b : Bool) : clear b 3105=true := by cases b <;> decide +kernel

private theorem absent (b : Bool) : ∀r : Fin 3105,¬∀j : Fin 11,
    passage b (14275+r.val+j.val)=(0x539:Nat).testBit j.val :=
  fun r => clean (allClear b) r.isLt

variable {x : Row} {i : Nibble} {k t : Nat}

theorem earlyRead (g : With x i k) (h : t<14285) :
    run x t sensor=Fixed.tone i t :=
  Beacon.hears (n:=1347) (r:=reader) (y:=(step k).west
    (carry 8 (Stream.tape program (k+1)))) g (by decide) (by omega)

theorem late (g : With x i k) (w : With (run x 17380) (move k i) (k+1))
    (l : 14275≤t) (h : t<17390) :
    run x t sensor=passage (decide (k%3=2)) t := by
  unfold passage
  split
  · rw [earlyRead g (by omega),Fixed.tone,if_neg (by omega)]
  split
  · exact (show run x t sensor=run x (14285+(t-14285)) sensor by
      rw [show 14285+(t-14285)=t by omega]).trans (along g (by omega))
  split
  · exact (show run x t sensor=run x (15632+(t-15632)) sensor by
      rw [show 15632+(t-15632)=t by omega]).trans (front g (by omega))
  split
  · exact (show run x t sensor=run x (15944+(t-15944)) sensor by
      rw [show 15944+(t-15944)=t by omega]).trans (collected g (by omega))
  split
  · exact (show run x t sensor=run x (16992+(t-16992)) sensor by
      rw [show 16992+(t-16992)=t by omega]).trans (landed g (by omega))
  have v := earlyRead w (t:=t-17380) (by omega)
  rwa [←run_add,show 17380+(t-17380)=t by omega,Fixed.tone,if_neg (by omega)] at v

theorem exclude (g : With x i k) (w : With (run x 17380) (move k i) (k+1))
    (l : 14275≤t) (h : t<17380) : ¬found x t := by
  intro u
  apply absent (decide (k%3=2)) ⟨t-14275,by omega⟩
  intro j
  dsimp only
  rw [show 14275+(t-14275)=t by omega,←late g w (by omega) (by omega)]
  exact u _ j.isLt

end Rule30.TagRelay.Apex.Tag.Short
