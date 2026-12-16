import Rule30.DrumPitchShadowTable

/-! Two dark lamp columns and every pin low through one waiting group. Only the boundary packet and these measured traces are prescribed during a blank. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def blank (f y : Bool) (s : Mark) := if f then token y s else middle s

def route (f y : Bool) (s : Mark) : DrumMirror.Rail.Bounds := [
  [(22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331")],
  [(22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331")],
  [(21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331")],
  [(22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331")],
  [(22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331")],
  [(21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331")],
  [(21, "33331"), (21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331")],
  [(19, "33331"), (18, "33331"), (21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331")],
  [(21, "33331"), (23, "13333"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331")],
  [(21, "33331"), (21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331")],
  [(19, "33331"), (18, "33331"), (21, "33313"), (20, "33133"), (20, "33331"), (22, "33331"), (22, "33313"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331")],
  [(21, "33331"), (23, "13333"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331"), (24, "31333"), (24, "33331"), (23, "33331"), (23, "33331"), (22, "33331")]][6*f.toNat+3*y.toNat+s.val]!

def cut (f y : Bool) (s : Mark) (i : Nat) : Nat := [
  [320585, 205897, 975945, 730185, 107593],
  [730185, 107593, 320585, 205897, 975945],
  [975945, 730185, 107593, 320585, 205897],
  [320585, 205897, 975945, 730185, 107593],
  [730185, 107593, 320585, 205897, 975945],
  [975945, 730185, 107593, 320585, 205897],
  [321093, 205897, 975945, 730185, 107593],
  [976453, 107593, 320585, 205897, 975945],
  [321349, 730185, 107593, 320585, 205897],
  [321093, 205897, 975945, 730185, 107593],
  [976453, 107593, 320585, 205897, 975945],
  [976709, 730185, 107593, 320585, 205897]][6*f.toNat+3*y.toNat+s.val]![i]!

theorem returnTo : ∀f y s,DrumMirror.Rail.check 20 (middle s)
    (plain 5) (route f y s) 20 (blank f y s)=true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem front : ∀f y s,∀i : Fin 5,DrumMirror.Rail.check 20 (cut f y s i.val)
    (plain i.val) ((route f y s).take (3*i.val)) 20 (blank f y s)=true ∧
    (cut f y s i.val).testBit 11=false := by decide +kernel

theorem dark : ∀f y s r,
    (evolve (join 1 19 153202 (cut f y s (col r))) 8).testBit 22=false := by decide +kernel

variable {x : Row} {ys : List Nat} {f y : Bool} {s : Mark}

theorem advance (h : Held x (plain 5++ys) 20 (blank f y s)) :
    Held (stepBy x 5) ys 20 (middle s) := by
  have a := h.pass (safePlain _) (returnTo f y s)
  rw [lengths] at a
  exact a

theorem early (h : Held x (plain 5++ys) 20 (blank f y s)) (i : Nat) (l : i<5) :
    Held (stepBy x i) (plain (5-i)++ys) 20 (cut f y s i) := by
  rw [show plain 5=plain i++plain (5-i) by rw [← plain_add,show i+(5-i)=5 by omega],
    List.append_assoc] at h
  have a := h.pass (safePlain _) (front f y s ⟨i,l⟩).1
  rw [lengths] at a
  exact a

theorem pinLow (h : Held x (plain 5++ys) 20 (blank f y s)) (i : Nat) (l : i<5) :
    stepBy x i 11=false :=
  ((early h i l).data 11 (by decide)).symm.trans (front f y s ⟨i,l⟩).2

theorem darkAt (h : Held x (plain 5++ys) 20 (blank f y s)) (r : Bool) :
    probe (stepBy x (col r))=false := by
  have a := early h (col r) (by cases r <;> decide)
  have u : ∃zs,DrumMirror.Rail.Tape (stepBy x (col r)) (153202::zs) := by
    cases r <;> exact ⟨_,a.tape⟩
  obtain ⟨zs,w⟩ := u
  have d := ((w.next single).1.append a.data).after (m:=23) 8 (by decide)
  exact (d 22 (by decide)).symm.trans (dark f y s r)

end Rule30.DrumPitch.Carry.Shadow
