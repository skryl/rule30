import Rule30.DrumEastLampGateTable

/-! All sixteen Boolean writes use the same prefix from the lamp. Only
the next six commands vary. After another 244 plain commands the complete
port packet has been restored, even after a diagnostic lamp flip. -/
namespace Rule30.DrumEast.Lamp.Gate
open DrumMirror.Rail (Held check Bounds)
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (safe)
open Roll (plain safePlain)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def result (g : Op) (lamp pending : Bool) : Bool :=
  g.val.testBit (2*lamp.toNat+pending.toNat)

theorem nand : ∀a b,result 7 a b=(!(a && b)) := by decide +kernel
theorem copy : ∀a b,result 12 a b=a := by decide +kernel

def finish (g : Op) := commands g++plain 244

theorem count : ∀g,(finish g).length=250 := by decide +kernel
-- Separate kernel checks bound peak memory on a clean build.
abbrev Valid (g : Op) := (commands g).all safe=true ∧ ∀ a b f,
  let w := result g (xor a f) b
  check (size b w) (port b w) (finish g)
    (unpack 250 729 (hint g a b f)) 729 (ready a b f)=true

private theorem valid0 : Valid 0 := by decide +kernel
private theorem valid1 : Valid 1 := by decide +kernel
private theorem valid2 : Valid 2 := by decide +kernel
private theorem valid3 : Valid 3 := by decide +kernel
private theorem valid4 : Valid 4 := by decide +kernel
private theorem valid5 : Valid 5 := by decide +kernel
private theorem valid6 : Valid 6 := by decide +kernel
private theorem valid7 : Valid 7 := by decide +kernel
private theorem valid8 : Valid 8 := by decide +kernel
private theorem valid9 : Valid 9 := by decide +kernel
private theorem valid10 : Valid 10 := by decide +kernel
private theorem valid11 : Valid 11 := by decide +kernel
private theorem valid12 : Valid 12 := by decide +kernel
private theorem valid13 : Valid 13 := by decide +kernel
private theorem valid14 : Valid 14 := by decide +kernel
private theorem valid15 : Valid 15 := by decide +kernel

theorem checked : (g : Op) → Valid g
  | 0 => valid0
  | 1 => valid1
  | 2 => valid2
  | 3 => valid3
  | 4 => valid4
  | 5 => valid5
  | 6 => valid6
  | 7 => valid7
  | 8 => valid8
  | 9 => valid9
  | 10 => valid10
  | 11 => valid11
  | 12 => valid12
  | 13 => valid13
  | 14 => valid14
  | 15 => valid15
  | ⟨_+16,h⟩ => by omega

theorem protectedFinish (g : Op) : (finish g).all safe=true := by
  rw [finish,List.all_append,(checked g).1,safePlain];rfl

def stem := plain 8++transport.take 269
def plan (a b f : Bool) : Bounds :=
  (if f then revisedPlan a b else actualPlan a b).take 277

private theorem prefixSafe {xs : List Nat} (h : xs.all safe=true) (k : Nat) :
    (xs.take k).all safe=true := by
  rw [← List.take_append_drop k xs,List.all_append,Bool.and_eq_true] at h
  exact h.1

private theorem joinSafe {xs ys : List Nat} (h : xs.all safe=true) (k : ys.all safe=true) :
    (xs++ys).all safe=true := by
  rw [List.all_append,h,k];rfl

theorem protectedStem : stem.all safe=true :=
  joinSafe (safePlain 8) (prefixSafe protectedTransport 269)

theorem before : ∀a b f,
    check 729 (ready a b f) stem (plan a b f) 680 (sent a b f)=true := by
  decide +kernel

def leg (g : Op) := stem++(finish g++plain 81)
def script (g : Op) := approach++153202::leg g

theorem length (g : Op) : (script g).length=660 := by
  rw [script,List.length_append,List.length_cons,leg,List.length_append,
    List.length_append,count]
  rfl

variable {x : Row} {ys : List Nat} {a b f : Bool} {g : Op}

theorem arriving (h : Held x (leg g++ys) 680 (sent a b f)) :
    let w := result g (xor a f) b
    Held (frame x 527) (plain 81++ys) (size b w) (port b w) := by
  rw [leg,List.append_assoc,List.append_assoc] at h
  have z := (h.pass protectedStem (before a b f)).pass (protectedFinish g) ((checked g).2 a b f)
  rw [← frame_add,count] at z
  exact z

theorem activity (h : Held x (script g++ys) 690 (wide a b)) (f : Bool) :
    let w := result g (xor a f) b
    run (frame x 51) 8 11=a ∧
    Held (contact x f) (plain 81++ys) (size b w) (port b w) := by
  rw [script,List.append_assoc,List.cons_append] at h
  obtain ⟨p,v⟩ := emit (h.pass safeApproach (positioned a b)) f
  exact ⟨p,arriving v⟩

theorem cycle (h : Held x (script g++ys) 690 (wide a b)) (f : Bool) :
    let w := result g (xor a f) b
    contact x f 517=w ∧ Held (next x f) ys 690 (wide b w) :=
  release (activity h f).2

theorem overwrite (h : Held x (script g++ys) 690 (wide a b)) (f v : Bool) :
    Held (replace x f v) ys 690 (wide b v) :=
  write (activity h f).2 v

end Rule30.DrumEast.Lamp.Gate
