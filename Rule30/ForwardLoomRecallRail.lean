import Rule30.ForwardLoomRecallEnd

/-! Transfer a quiet Seam script to an arbitrary continuation.
Only the ordinary input bits enter this part of the western row. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

def pre : Word → Rail → Rail
  | [],p => p
  | c::w,p => shove (pre w p) c

def line (w : Word) (p : Rail) (x : Nat) := build (pre w p) x

def Clean : Word → Nat → Prop
  | [],_ => True
  | c::w,x => (c=false → x.testBit 0=false) ∧ Clean w (tick c x)

theorem append (w u : Word) (p : Rail) : pre (w++u) p=pre w (pre u p) := by
  induction w <;> simp [pre, *]

theorem wired (w u : Word) (x : Nat) : cell (w++u) x=line w (tape u) x := by
  unfold cell line
  apply congrArg (fun p => build p x)
  induction w <;> simp [pre,tape, *]

theorem fixed {p : Rail} {n : Nat} (g : Probe.Fixed p n) (w : Word) :
    Probe.Fixed (pre w p) (n+4*w.length) := by
  induction w with
  | nil => exact g
  | cons c w ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    exact ih.more c false

variable {w : Word} {x : Nat} {p : Rail} {Y : Row}

theorem low {c : Bool} (h : Clean (c::w) x) :
    run (line (c::w) p x) 1=line w p (tick c x) := Watched.Control.one _ _ _ h.1

theorem clean (g : Gap (line w p x) w.length Y) : Clean w x := by
  induction w generalizing x with
  | nil => exact True.intro
  | cons c w ih =>
    have e (a : c=false) : x.testBit 0=false :=
      Bool.eq_false_iff.mpr fun k =>
        g.silent 0 (by simp) ((alarm_iff _).mpr ⟨a,k⟩)
    have u : run (line (c::w) p x) 1=line w p (tick c x) := Watched.Control.one _ _ _ e
    rw [List.length_cons,Nat.add_comm] at g
    refine ⟨e,ih ⟨?_,?_⟩⟩
    · rw [←u,←run_add,g.eq]
    intro j l
    rw [←u,←run_add]
    exact g.silent _ (by omega)

theorem Clean.done (h : Clean w x) (q : Rail) :
    Gap (line w q x) w.length (build q (Store.feed w x)) := by
  induction w generalizing x with
  | nil => exact Gap.refl _
  | cons c w ih =>
    rw [List.length_cons,Nat.add_comm,Store.feed]
    exact (Gap.single _ _ _ h.1).trans (ih h.2)

end Rule30.ForwardLoom.Recall
