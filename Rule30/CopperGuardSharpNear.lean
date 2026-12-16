import Rule30.CopperGuardSharp

/-! A competing marker within the gate window would require
agreement of both its western phase and its eastern bits. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

variable {x : Row} {s a b i : Int} {t : Nat}

def QuietBand (x : Row) (a : Int) (t : Nat) :=
  Band x a (2+39*↑t) 8 (mask t) ∧ (t=0 → x (a+3)=true)

def allowed (t v : Nat) := (mask t).testBit v=true ∧ (t=0 → v.testBit 3=true)

instance (t v : Nat) : Decidable (allowed t v) := by unfold allowed;infer_instance

theorem allowedWord (h : QuietBand x a t) : allowed t (word x a 8) := by
  refine ⟨h.1.2,?_⟩
  rw [word_bit _ _ (show 3<8 by decide)]
  exact h.2

set_option maxHeartbeats 3000000 in
private theorem table : ∀k : Fin 11, ∀d : Fin 9,
    (∀j : Fin 7, min 0 ((d.val:Int)-1)-4≤↑j.val-7 →
      bit (2+39*↑k.val+(↑j.val-7))=expected (↑j.val-7-(↑d.val-1))) →
    ∀v : Fin 256, allowed k.val v.val →
      (∀j : Fin 8, j.val≤d.val →
        v.val.testBit j.val=expected (↑j.val-(↑d.val-1))) → k.val=0 ∧ d.val=1 := by decide +kernel

theorem near (h : QuietBand x a t) (u : t≤10) (r : s≤a) (l : s≤b)
    (v : a≤b+1) (w : b<a+8) (f : Pin x s b) : t=0 ∧ b=a := by
  let d : Fin 9 := ⟨(b+1-a).toNat,by omega⟩
  have eq : (d.val:Int)=b+1-a := by unfold d;dsimp;omega
  suffices t=0 ∧ d.val=1 by omega
  apply table ⟨t,by omega⟩ d _ ⟨word x a 8,short ..⟩ (allowedWord h)
  · intro j g
    dsimp only
    rw [word_bit _ _ j.isLt,f _ (by omega) (by omega)]
    congr 1;omega
  intro j g
  dsimp only
  have z := f (a+(↑j.val-7)) (by omega) (by omega)
  rw [h.1.1 _ (by omega)] at z
  rw [show (↑j.val:Int)-7-(↑d.val-1)=a+(↑j.val-7)-b by omega,←z]
  exact same (by omega)

end Rule30.Copper.GuardSharp
