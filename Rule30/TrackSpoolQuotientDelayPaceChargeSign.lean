import Rule30.TrackSpoolQuotientDelayPaceChargeFeedback

/-!
An unclocked local signature for the first stored write. Watch one
right-moving ray for 15 ticks, oldest bit first. Neither accepted word
can occur anywhere on the idle cycle. The actual first common departure
completes one word, identifying the new singleton without a clock.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Sign
open HiddenTile (Strip)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half.Band (Pair Idle)
open Ruler (frame)
set_option maxHeartbeats 96000000
set_option maxRecDepth 16000
set_option Elab.async false

def pattern (b : Bool) := if b then 0x2a55 else 0x1454
def Seen (f : Nat → Row) (k : Int) (t : Nat) (b : Bool) :=
  14≤t ∧ ∀i : Fin 15,f (t-14+i.val) k=(pattern b).testBit i.val
def Mark (f : Nat → Row) (k : Int) (t : Nat) := ∃b,Seen f k t b
def First (f : Nat → Row) (k : Int) (t : Nat) :=
  Mark f k t ∧ ∀i,i<t → ¬Mark f k i

theorem absent : ∀p : Fin 1088,∀b : Bool,
    ¬∀i : Fin 15,(edge (p.val+i.val)).testBit 0=(pattern b).testBit i.val := by
  decide +kernel

theorem active : ∀b : Bool, (pattern b).testBit 14=false ∧
    (pattern b).testBit 0=b ∧
    ∀i : Fin 14,(edge (wait b-14+i.val)).testBit 0=(pattern b).testBit i.val := by
  decide +kernel

variable {x : Row} {j : Int} {A q t r : Nat} {b : Bool} {f : Nat → Row}

theorem bit {c : Nat → Nat} (h : Pair c x j t) : x j=(c t).testBit 0 := by
  obtain ⟨v,d,u⟩ := h.small
  have e := d 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [←u,e]
  exact (by decide : ∀p : Fin 4,p.val.testBit 0=(eff p.val).testBit 0) v

theorem quiet (h : Idle (drive A) x j t) (l : r<t) :
    ¬Mark (frame x) j r := by
  rintro ⟨v,_,u⟩
  apply absent ⟨(offset A+(r-14))%1088,by omega⟩ v
  intro i
  dsimp only
  have e := u i
  rw [bit (h _ (by omega)),drive,
    show edge (offset A+(r-14+i.val))=edge ((offset A+(r-14))%1088+i.val) by
      rw [edge,edge,show (offset A+(r-14+i.val))%1088=
        ((offset A+(r-14))%1088+i.val)%1088 by omega]] at e
  exact e

theorem seen (h : Idle (drive A) x j (date A q b))
    (a : frame x (date A q b) j=false) : Seen (frame x) j (date A q b) b := by
  have l : 14≤wait b := by cases b <;> decide
  refine ⟨by rw [←lag];omega,?_⟩
  intro i
  by_cases k : i.val<14
  · rw [bit (h _ (by rw [←lag];omega)),←lag,
      show atTime A q+wait b-14+i.val=atTime A q+(wait b-14+i.val) by omega,aligned]
    exact (active b).2.2 ⟨i.val,k⟩
  rw [show i.val=14 by omega,show date A q b-14+14=date A q b by rw [←lag];omega,
    a,(active b).1]

theorem unique (a : First f j t) (d : First f j r) : t=r := by
  have l : ¬t<r := fun g => d.2 t g a.1
  have u : ¬r<t := fun g => a.2 r g d.1
  omega

theorem flag (a : Seen f j t b) : f (t-14) j=b := by
  have e := a.2 ⟨0,by decide⟩
  dsimp only at e
  rw [Nat.add_zero,(active b).2.1] at e
  exact e

theorem detect (h : Idle (drive A) x j (date A q b))
    (a : Strip (frame x (date A q b)) j 8 62) :
    First (frame x) j (date A q b) ∧ Seen (frame x) j (date A q b) b := by
  have g := a 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at g
  have v := seen h g
  exact ⟨⟨⟨b,v⟩,fun _ l => quiet h l⟩,v⟩

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Sign
