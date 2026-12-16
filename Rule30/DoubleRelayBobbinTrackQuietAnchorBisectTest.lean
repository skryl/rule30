import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareResume
import Rule30.TrackReturnSearch

/-! One local test per phase. A first failure after a passing
phase witnesses a derivative with many minority values. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square
open TrackReturn (bisect finds)
set_option Elab.async false

def slopes (n : Nat) (f : Nat → Paint) (j : Nat) :=
  tilt (n+1) (slope (f 0) j)
def verify (n : Nat) (f : Nat → Paint) (i : Nat) :=
  (List.range (n+1)).all fun j =>
    decide (4*((n+1)*few (n+1) (slope (f i) j))<2^(n+1)) &&
    (tilt (n+1) (slope (f i) j)==slopes n f j)
def signal (n : Nat) (f : Nat → Paint) (i : Nat) :=
  tilt (n+1) (residual (f i) (slopes n f))

variable {n p d : Nat} {f : Nat → Paint}

theorem checked (i : Nat) :
    verify n f i=true ↔ Narrow n (f i) ∧
      ∀j<n+1,tilt (n+1) (slope (f i) j)=slopes n f j := by
  rw [verify,List.all_eq_true]
  simp only [List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun j l => (h j l).1,fun j l => (h j l).2⟩,
    fun h j l => ⟨h.1 j l,h.2 j l⟩⟩

theorem beginAt : verify n f 0=true ↔ Narrow n (f 0) :=
  (checked 0).trans ⟨And.left,fun h => ⟨h,fun _ _ => rfl⟩⟩

theorem next (s : Sweep f) {i : Nat} (x : verify n f i=true) (y : verify n f (i+1)=false) :
    ¬Narrow n (f (i+1)) := by
  intro h
  obtain ⟨a,t⟩ := (checked _).mp x
  have e : verify n f (i+1)=true := by
    apply (checked _).mpr
    refine ⟨h,fun j l => ?_⟩
    have u := stay (t:=false) (narrow a l) (narrow h l)
      (fun w => by rw [Bool.xor_false];exact congrFun (slopeSweep s j i) w)
    rw [Bool.xor_false] at u
    exact u.symm.trans (t j l)
  exact Bool.false_ne_true (y.symm.trans e)

theorem level {i : Nat} (x : verify n f i=true) :
    clearAt (n+1) (residual (f i) (slopes n f)) := by
  obtain ⟨a,t⟩ := (checked _).mp x
  exact flat a t

theorem last (a : Anti f p) (h : verify n f 0=true) :
    signal n f p= !signal n f 0 := by
  apply reverse (level h)
  intro w
  have g : f p (false::w)= !f 0 (false::w) := by simpa using a 0 (false::w)
  simp only [residual,Axis.cross,side,g]
  exact (show ∀b z : Bool,((!b) ^^ z)= !(b ^^ z) by decide) _ _

theorem step {i : Nat} (s : Second f d) (u : verify n f i=true)
    (v : verify n f (i+d)=true) :
    signal n f i=(signal n f (i+d) ^^ slopes n f 0) := by
  apply stay (level u) (level v)
  intro w
  simp only [residual,Axis.cross,side,linear,Bool.false_and,Bool.true_and,Bool.false_xor]
  rw [s i w]
  exact (show ∀b c z : Bool,(b ^^ (c ^^ z))=((b ^^ z) ^^ c) by decide) _ _ _

theorem twice {i : Nat} (s : Second f d) (u : verify n f i=true)
    (v : verify n f (i+d)=true) (w : verify n f (i+d+d)=true) :
    signal n f i=signal n f (i+d+d) := by
  rw [step s u v,step s v w]
  exact (show ∀a b : Bool,((a ^^ b) ^^ b)=a by decide) _ _

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
