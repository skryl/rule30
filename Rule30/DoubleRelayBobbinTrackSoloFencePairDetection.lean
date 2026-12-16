import Rule30.DoubleRelayBobbinTrackSoloFencePairReady

/-! An instantaneous edit to the launch controls the first detector opportunity. A positive source creates two adjacent lows, and either outcome permits immediate restart. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable {s : Job} {p : Stage s} {x : Row}

theorem Ready.wired (h : Ready p x) :
    Wire.Open (run x (fire p)) (11+↑(steps p)) (steps p) := by
  intro j l
  have d : Keep (supply p) x (fire p+steps p+1) := h
  have e := (loaded p).1 j l
  rw [←run_add] at e ⊢
  exact (light_cone (fun i r _ => (d i (by omega)).symm)).trans e

theorem Ready.copy (h : Ready p x) (b : Bool) (j : Nat) (l : j≤steps p) :
    run (Wire.set (run x (fire p)) (11+↑(steps p)) b) j 11=
      run (Wire.set (run (supply p) (fire p)) (11+↑(steps p)) b) j 11 := by
  have d : Keep (supply p) x (fire p+steps p+1) := h
  apply light_cone
  intro i g _
  rw [Wire.set,Wire.set]
  split
  · rfl
  exact light_cone (fun r m _ => (d r (by omega)).symm)

theorem Ready.toggle (h : Ready p x) (b : Bool) :
    alarm (Wire.set (run x (fire p)) (11+↑(steps p)) b) (steps p-1) ↔ b=true := by
  have u := room p
  rw [alarm,show steps p-1+1=steps p by omega,h.copy _ _ (by omega),
    h.copy _ _ (by omega : steps p≤steps p),(loaded p).one (by omega),(loaded p).output]
  cases b <;> decide

theorem Ready.output (h : Ready p x) :
    run x (arrival p) 11=(!heads s.source s.payload p.rank) := by
  have a := (h.copy (run x (fire p) (11+↑(steps p))) _ (Nat.le_refl _)).trans
    ((loaded p).output _)
  rwa [Wire.same,←run_add,h.launched] at a

theorem Ready.positive (h : Ready p x) {t : Nat} (e : t+1=arrival p) :
    alarm x t ↔ heads s.source s.payload p.rank=true := by
  have q := room p
  have a := h.toggle (run x (fire p) (11+↑(steps p)))
  rw [Wire.same,h.launched,alarm,←run_add,←run_add] at a
  unfold arrival at e
  rwa [show fire p+(steps p-1)=t by omega,show fire p+(steps p-1+1)=t+1 by omega] at a

theorem Ready.classified (h : Ready p x) {t : Nat} (l : p.beginAt≤t)
    (q : t<arrival p+1) (guard : run x (arrival p+1) 11=true) :
    alarm x t ↔ t+1=arrival p ∧ heads s.source s.payload p.rank=true := by
  rcases Nat.lt_trichotomy (t+1) (arrival p) with a|a|a
  · exact iff_of_false (h.quiet l a) (by omega)
  · rw [h.positive a,and_iff_right a]
  exact iff_of_false (fun w => by
    have g := w.2
    rw [show t=arrival p by omega,guard] at g
    contradiction) (by omega)

theorem Ready.earliest (h : Ready p x) (b : Bool) {j : Nat} (l : j<steps p-1) :
    ¬alarm (Wire.set (run x (fire p)) (11+↑(steps p)) b) j := by
  intro a
  have q := room p
  have f := p.margin
  rw [alarm,Wire.earlier _ _ _ _ _ (by omega),Wire.earlier _ _ _ _ _ (by omega),
    ←run_add,←run_add,←Nat.add_assoc] at a
  exact h.quiet (t:=fire p+j) (by omega) (by unfold arrival;omega) a

/-- No correction cell after receipt is used. The final output and
the entire initial strip through depth arrival use the old pins. -/
theorem Ready.literal (h : Ready p x) (d : Nat) (l : p.depth<d) (r : d≤arrival p) :
    x (11-↑d)=Wire.control p.depth (steps p) (Wire.pins p.depth (steps p) x) (11-↑d) := by
  have f : Keep (supply p) x (arrival p+1) := h
  have eq : Wire.pins p.depth (steps p) x=Wire.pins p.depth (steps p) (supply p) := by
    have g := (f.rev.small (show p.depth+1≤arrival p+1 by rw [release];omega)).through
    funext t
    exact Prod.ext (Ruler.same g _ _ (Int.le_refl _)) (Ruler.same g _ _ (by omega))
  rw [eq,←f _ (by omega)]
  exact (patch p).literal (by have := room p;omega) d l (by rw [release] at r;omega)

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
