import Rule30.DrumEastDual

/-! The same 43-block second pickup is a standalone two-input OR
unit. Its inputs are the ordinary pin and one remote physical site.
The entire following Carry policy and western stock are common. -/
namespace Rule30.DrumEast.Dual
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

def ports (a b : Bool) := middle 0 ^^^ mask 556 b ^^^ mask 11 a

def extra (a : Bool) : Bounds :=
  if a then [(643,"33133"),(645,"33313"),(648,"33313"),(648,"33133"),(650,"33313"),(651,"31333"),
    (650,"33331"),(653,"33133"),(654,"33331"),(653,"33331"),(653,"33331"),(653,"33313"),
    (656,"33313"),(659,"33331"),(661,"33331"),(662,"33313"),(662,"33331"),(665,"31333"),
    (666,"33331"),(665,"33331"),(667,"33331"),(668,"13333"),(667,"31333"),(670,"33331"),
    (673,"33133"),(672,"33331"),(672,"33331"),(675,"33331"),(675,"33331"),(677,"33331"),
    (680,"33331"),(681,"33331"),(684,"13333"),(684,"33331"),(680,"33331"),(683,"13333"),
    (685,"13333"),(687,"33331"),(688,"33331"),(690,"31333"),(692,"13333"),(692,"33331"),
    (693,"33331"),(692,"13333"),(692,"33331"),(690,"33331"),(692,"33133"),(692,"31333"),
    (694,"33133"),(696,"33133"),(694,"33331"),(696,"31333"),(697,"33331"),(696,"33331"),
    (695,"3131311"),(695,"13333"),(696,"33331"),(696,"33313"),(692,"33331"),(692,"33331"),
    (692,"33331"),(692,"33331"),(692,"33331"),(689,"33331"),(690,"33331"),(690,"33331"),
    (689,"33331"),(690,"33331"),(689,"33331"),(688,"33331"),(689,"33331"),(689,"33331"),
    (689,"33133"),(690,"33313"),(687,"33133"),(687,"33313"),(688,"33331"),(686,"33331"),
    (687,"33331"),(689,"33331"),(692,"33133"),(692,"33133"),(695,"33313"),(694,"33133"),
    (695,"31333"),(698,"33313"),(701,"33331"),(702,"33331"),(700,"33331"),(699,"33331"),
    (698,"13333"),(700,"31333"),(700,"3113131"),(698,"33313"),(701,"33331"),(703,"33331"),
    (703,"13333"),(703,"33331"),(704,"13333"),(708,"33331"),(709,"33331"),(711,"33331"),
    (712,"31333"),(712,"33331"),(712,"33133"),(711,"33331"),(709,"33331"),(711,"33313"),
    (713,"33133"),(711,"33331"),(709,"33331"),(711,"33331"),(713,"31333"),(711,"33313"),
    (708,"33331"),(708,"33313"),(712,"31333"),(713,"33331"),(712,"1133311"),(714,"33313"),
    (715,"33133"),(714,"33331"),(717,"33133"),(718,"31333"),(718,"1133131"),(716,"33331"),
    (717,"33313"),(718,"33331"),(718,"33331")]
  else [(643,"33133"),(645,"33313"),(648,"33313"),(648,"33133"),(650,"33313"),(651,"31333"),
    (650,"33331"),(653,"33133"),(654,"33331"),(653,"33331"),(653,"33331"),(653,"33313"),
    (656,"33313"),(659,"33331"),(661,"33331"),(662,"33313"),(662,"33331"),(665,"31333"),
    (666,"33331"),(665,"33331"),(667,"33331"),(668,"13333"),(667,"31333"),(670,"33331"),
    (673,"33133"),(672,"33331"),(672,"33331"),(675,"33331"),(675,"33331"),(677,"33331"),
    (680,"33331"),(681,"33331"),(684,"13333"),(684,"33331"),(680,"33331"),(679,"33331"),
    (679,"33313"),(678,"33313"),(679,"33313"),(677,"1331311"),(675,"33331"),(678,"13333"),
    (677,"31333"),(680,"33331"),(680,"33331"),(683,"33313"),(682,"33313"),(683,"33313"),
    (684,"33331"),(682,"33331"),(682,"31333"),(681,"33331"),(683,"33331"),(683,"33133"),
    (682,"33313"),(684,"33133"),(687,"33313"),(687,"33331"),(686,"33331"),(685,"33313"),
    (686,"33313"),(687,"31333"),(687,"31333"),(688,"31333"),(690,"33313"),(692,"33331"),
    (695,"33331"),(697,"33331"),(697,"33331"),(693,"33331"),(693,"33331"),(695,"13333"),
    (697,"33331"),(699,"33331"),(699,"33331"),(699,"33331"),(700,"33331"),(701,"33133"),
    (701,"33313"),(703,"33331"),(702,"33313"),(701,"33133"),(703,"13333"),(704,"33331"),
    (706,"33313"),(709,"33133"),(711,"33331"),(713,"33331"),(711,"33331"),(711,"33331"),
    (712,"13333"),(711,"33331"),(710,"13333"),(713,"33331"),(716,"33133"),(716,"33331"),
    (715,"33331"),(715,"33313"),(717,"33313"),(716,"33313"),(716,"33331"),(714,"33331"),
    (714,"33331"),(711,"33331"),(704,"33331"),(704,"31333"),(704,"33331"),(705,"33313"),
    (706,"33133"),(706,"33133"),(708,"33313"),(710,"13333"),(712,"33331"),(712,"33331"),
    (713,"33331"),(715,"33331"),(715,"33331"),(718,"33313"),(720,"31333"),(721,"33331"),
    (721,"33331"),(722,"33331"),(723,"33133"),(722,"33331"),(721,"33313"),(722,"33331"),
    (725,"33331"),(728,"33313"),(731,"33331")]

theorem extraTest : ∀a, check 20 977993 second (extra a) 640 (ports a true)=true := by
  decide +kernel

theorem sites : ∀a b, (ports a b).testBit 11=a ∧ (ports a b).testBit 556=b := by
  decide +kernel

theorem independent (i : Nat) (h : i≠11) (k : i≠556) (a b : Bool) :
    (ports a b).testBit i=(middle 0).testBit i := by
  rw [ports,Nat.testBit_xor,Nat.testBit_xor,maskOff k,maskOff h]
  simp

theorem feed : ∀a b, Packet.agree 20 (ports a b) (Carry.feed true a)=true := by
  decide +kernel

theorem combine {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (second++ys) 640 (ports a b)) :
    Held (frame x 129) ys 20 (Carry.feed true (a || b)) := by
  cases b with
  | true =>
    have e := h.pass protectedSecond (extraTest a)
    rw [Bool.or_true]
    exact e
  | false =>
    have d : ports a false=operand 0 a := by cases a <;> decide +kernel
    rw [d] at h
    have e := h.pass protectedSecond (testedGate 0 a)
    have r : 975945+2048*(gate 0 a).toNat=Carry.feed true (a || false) := by cases a <;> rfl
    rw [r] at e
    exact e

def direct (p : Carry.Policy) (n : Nat) (a b : Bool) (tail : Row) :=
  shift (raw p n second 640 (ports a b) tail) (-12)

variable (p : Carry.Policy) (n : Nat) (a b : Bool) (tail : Row)

theorem inputPair : direct p n a b tail (-1)=a ∧ direct p n a b tail 544=b := sites a b

theorem same (u v : Bool) (i : Int) (h : i≠-1) (k : i≠544) :
    direct p n a b tail i=direct p n u v tail i := by
  simp only [direct,shift,raw]
  split
  · rfl
  split
  · exact (independent _ (by omega) (by omega) a b).trans
      (independent _ (by omega) (by omega) u v).symm
  rfl

theorem register : Packet.Has (Carry.stage (direct p n a b tail) 0) 0 20 (Carry.feed true a) := by
  rw [direct,coordinates,Nat.mul_zero,frame_zero]
  exact (supply p n tail second 640 (ports a b) 0).data.replace (by decide) (feed a b)

theorem directLive : Carry.Live p n 0 (Carry.stage (direct p n a b tail) 43) true (a || b) := by
  intro r
  rw [direct,coordinates]
  exact combine (supply p n tail second 640 (ports a b) r)

theorem directPin : run (direct p n a b tail) 1677 (-775)=(a || b) :=
  (directLive p n a b tail).arrival

end Rule30.DrumEast.Dual
