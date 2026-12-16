import Rule30.CouplerLead

/-! The predecessor is read from one ordinary row, on the
same orbit and before the low appears. -/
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

def contacts (x : Row) (a : Int) := hot (word x a 11)
def Warning (x : Row) (a : Int) := late (word x a 11)

theorem through (h : Ready x a) (r : x (a+3)=true) (l : t≤11) :
    Band (run x t) a (2+39*↑t) 11 (sheet (contacts x a) t) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    have v := (start h.1).mpr (fun y => Bool.false_ne_true ((h.2.1.mp y).symm.trans r))
    refine ⟨h.1.1,beginAt ⟨word x a 11,short ..⟩ ?_ ?_⟩
    · rw [show (256:Nat)=2^8 by decide,Port.shrink _ _ _ _ (by decide)];exact v
    rw [word_bit _ _ (by decide)];exact r
  | succ t ih =>
    have y := (ih (by omega)).next (fixed (by decide) (table _ ⟨t,by omega⟩))
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero,
      show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at y
    exact y

theorem read (h : Ready x a) (r : x (a+3)=true) :
    run x 11 (a+3)=false ↔ contacts x a=true := by
  have v := through h r (t:=11) (by decide)
  have u := endAt _ ⟨word (run x 11) a 11,short ..⟩ v.2
  dsimp only at u
  rw [word_bit _ _ (by decide)] at u
  rw [show run x 11 (a+3)=(!contacts x a) from u]
  simp

theorem clear (w : ∀j<k+1,¬Low x a j) : run x (11*k) (a+3)=true := by
  cases e : run x (11*k) (a+3) with
  | false => exact False.elim (w k (by omega) e)
  | true => rfl

theorem predict (h : Ready x a) (w : ∀j<k+1,¬Low x a j) :
    Low x a (k+1) ↔ contacts (run x (11*k)) a=true := by
  rw [Low,Nat.mul_succ,run_add]
  exact read (before h (fun j l => w j (by omega))) (clear w)

theorem changed (h : Ready x a) (w : ∀j<k+2,¬Low x a j) :
    (sheet false 11).testBit (word (run x (11*(k+1))) a 11)=true := by
  have p : ∀j<k+1,¬Low x a j := fun j l => w j (by omega)
  have g := through (before h (k:=k) (fun j e => w j (by omega))) (clear p) (t:=11) (by decide)
  have v : contacts (run x (11*k)) a=false := by
    cases e : contacts (run x (11*k)) a with
    | false => rfl
    | true => exact False.elim (w (k+1) (by omega) ((predict h p).mpr e))
  rw [v] at g
  rw [Nat.mul_succ,run_add]
  exact g.2

theorem warning (h : Ready x a) (w : ∀j<k+2,¬Low x a j) :
    Low x a (k+2) ↔ Warning (run x (11*(k+1))) a :=
  (predict h w).trans (afterReturn _ (changed h w))

end Rule30.Coupler.Wicket.Lead
