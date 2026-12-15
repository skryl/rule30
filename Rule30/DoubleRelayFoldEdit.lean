import Rule30.DoubleRelayFoldTransfer

/-!
A write at the last instruction of a remainder block determines
the actual Y on the next full pass. Reversing that cell changes
every following bias and the first pair at the fixed receiver.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At flow low)
open Recurrent

def when (n : Nat) := writeAt n+11
def whereAt (m k : Nat) := Wire.site m (0::levels k).length-7
def edit (m k n : Nat) (x : Row) := toggle (run x (when n)) (whereAt m k)
def reload (n : Nat) := writeAt n+13
def round (a n : Nat) := reload n+65*(a+n)
def turn (k : Nat) := round 0 (k/2)

variable {x z w : Row} {m a n i : Nat} {b q : Bool}

theorem pin (h : At m x (bank a n b) q) :
    run x (when n) (whereAt m (a+n))=mix b q := by
  rw [when,run_add]
  exact ((written h).1.wrote).trans (Wire.copy _)

theorem load (h : At m x (bank a n b) q) :
    At m (run x (reload n)) (levels (a+n)) (mix b q) := by
  rw [reload,run_add];exact (written h).1.copy

theorem changed (h : At m x (bank a n b) q) :
    At m (run (edit m (a+n) n x) 2) (levels (a+n)) (!mix b q) := by
  have u := (written h).1.force
  rw [Wire.copy] at u
  rw [edit,when,run_add];exact u

theorem offset (a n : Nat) (b : Bool) :
    13*(bank a n b).length=when n+2+13*(levels (a+n)).length := by
  rw [bank,sliceLength];unfold when writeAt;omega

theorem route (h : At m x (bank a n b) q) :
    let t := when n
    let j := whereAt m (a+n)
    let r := mix b q
    let e := edit m (a+n) n x
    run x t j=r ∧ e j=(!r) ∧
    Live m ⟨.scan,a+n,r.toNat⟩ (run x (t+2)) ∧
    Live m ⟨.scan,a+n,(!r).toNat⟩ (run e 2) ∧
    Window.History x t j (!flow (bank a n b) q) (Wire.time m (bank a n b).length) := by
  have u := offset a n b
  refine ⟨pin h,by rw [edit,toggle,if_pos rfl,pin h],arrive (load h),arrive (changed h),?_⟩
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold whereAt Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have f := (written h).1.forcedReport
  rw [Wire.copy,carries,complement] at f
  rw [Wire.time,u,show when n+2+13*(levels (a+n)).length+Window.lag (Wire.horizon m)-when n=
    2+13*(levels (a+n)).length+Window.lag (Wire.horizon m) by omega,
    bank,through,carries,when,run_add]
  exact f

theorem returnAt (h : At m x (bank a n b) q) (p : 0<a+n) :
    At m (run x (round a n)) (front (a+n)) (mix b q) ∧
    Live m (begin 0 (sum (a+n) (mix b q))) (run x (round a n)) := by
  rw [round,run_add];exact restart (load h) p

theorem returned (h : At m x (bank a n b) q) (p : 0<a+n) :
    let u := when n
    let j := whereAt m (a+n)
    let r := run x u j
    let y := run x (round a n)
    let v := run (edit m (a+n) n x) (2+65*(a+n))
    let s := Wire.site m (front (a+n)).length
    y s=r ∧ v s=(!r) ∧
    Live m (begin 0 (sum (a+n) r)) y ∧ Live m (begin 0 (sum (a+n) (!r))) v := by
  have normal := returnAt h p
  have forced := restart (changed h) p
  dsimp only
  rw [pin h,run_add]
  exact ⟨normal.1.bit,forced.1.bit,normal.2,forced.2⟩

theorem rearm {k : Nat} (h : At m z (front k) q) (p : 0<k/2) :
    At m (run z (turn k)) (front (k/2)) (mix (low k) q) := by
  have a : At m z (bank 0 (k/2) (low k)) q := by
    rw [bank,Nat.zero_add];exact h
  have d := (returnAt a (by omega)).1
  rw [Nat.zero_add] at d;exact d

end Rule30.Two.Feedback.Five.Watch.Fold
