import Rule30.BobbinLogicTailBoundaryPulse

/-! Eleven common passive records accept all eight traces. A fixed
delay correction equalizes the baseline while retaining exactly one
extra pulse on the high command with an armed latch. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def encode : Fin 4 → Bits
  | 0 => (false,true)
  | 1 => (true,true)
  | 2 => (false,false)
  | _ => (true,false)

def update (b : Bool) (i : Fin 4) : Fin 4 := if b then 3 else i
def request (b : Bool) (i : Fin 4) := b && decide (i=0)
def gain (b : Bool) (i : Fin 4) : Nat :=
  if b then 9+(request b i).toNat else if i=0 ∨ i=1 then 10 else 9

def bridge := parse "01011000000"
def fixup : List Meter.Part := [.u0,.u0,.u4,.u0,.u0]
def body := bridge ++ Meter.instruction fixup

private theorem edge0 : Works (digits "220122012200020") (digits "2012202120121") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge1 : Works (digits "2012202120121") (digits "2002020001220122") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge2 : Works (digits "2002020001220122") (digits "20212121212121") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge3 : Works (digits "20212121212121") (digits "2002122212012202") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge4 : Works (digits "2002122212012202") (digits "2120") [true] 2 := by
  apply Field.single; decide +kernel

private theorem edge5 : Works (digits "22002") (digits "20202") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge6 : Works (digits "20202") (digits "2002121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge7 : Works (digits "22202") (digits "20021220122121") [false] 0 := by
  apply Field.single; decide +kernel

private theorem edge8 : Works (digits "20021220122121") (digits "202021") [true] 2 := by
  apply Field.single; decide +kernel

private theorem edge9 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge10 : Works (digits "22021") (digits "1222") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge11 : Works (digits "22212002") (digits "21221") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge12 : Works (digits "21221") (digits "20020202") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge13 : Works (digits "2212") (digits "200212201222") [false] 0 := by
  apply Field.single; decide +kernel

private theorem edge14 : Works (digits "200212201222") (digits "1222") [true] 2 := by
  apply Field.single; decide +kernel

theorem arrive (b : Bool) (i : Fin 4) :
    Works (mark b i) (label (encode (update b i))) bridge (gain b i) := by
  intro x s n
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  cases b <;> rcases v with rfl|rfl|rfl|rfl
  · exact edge0.follow (edge1.follow (edge2.follow
    (edge3.follow (edge4.follow (Link.e40.follow
    (Link.e32.follow (Link.e31.follow (Link.e10.follow
    (Link.e35.follow Link.e2)))))))))
  · exact edge5.follow (edge6.follow (Link.e21.follow
    (Link.e45.follow (Link.e46.follow (Link.e10.follow
    (Link.e35.follow (Link.e2.follow (Link.e26.follow
    (Link.e16.follow Link.e37)))))))))
  · exact edge7.follow (edge8.follow (edge9.follow
    (Link.e42.follow (Link.e44.follow (Link.e5.follow
    (Link.e24.follow (Link.e14.follow (Link.e35.follow
    (Link.e2.follow Link.e26)))))))))
  · exact edge10.follow (Link.e44.follow (Link.e5.follow
    (Link.e55.follow (Link.e55.follow (Link.e24.follow
    (Link.e14.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))))))
  · exact edge11.follow (edge12.follow (Link.e20.follow
    (Link.e67.follow (Link.e53.follow (Link.e30.follow
    (Link.e10.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))))))
  · exact edge10.follow (Link.e44.follow (Link.e5.follow
    (Link.e55.follow (Link.e55.follow (Link.e24.follow
    (Link.e14.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))))))
  · exact edge10.follow (Link.e44.follow (Link.e5.follow
    (Link.e55.follow (Link.e55.follow (Link.e24.follow
    (Link.e14.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))))))
  · exact edge13.follow (edge14.follow (Link.e5.follow
    (Link.e55.follow (Link.e55.follow (Link.e24.follow
    (Link.e14.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))))))

theorem collect (b : Bool) (i : Fin 4) :
    Works (mark b i) (label (encode (update b i))) body (26+(request b i).toNat) := by
  have z : ∀b : Bool,∀i : Fin 4,
      gain b i+Meter.pulses fixup (encode (update b i))=26+(request b i).toNat := by
    decide +kernel
  have v : ∀i, Meter.shift fixup (encode i)=encode i := by decide +kernel
  have h : Works (label (encode (update b i))) (label (encode (update b i)))
      (Meter.instruction fixup) (Meter.pulses fixup (encode (update b i))) := by
    have u : Works (label (encode (update b i)))
        (label (Meter.shift fixup (encode (update b i))))
        (Meter.instruction fixup) (Meter.pulses fixup (encode (update b i))) :=
      @Meter.certified fixup (encode (update b i))
    rw [v] at u
    exact @u
  rw [←z b i]
  intro x s n
  exact Works.follow (arrive b i) h

end Field.Pair.BoundaryPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
