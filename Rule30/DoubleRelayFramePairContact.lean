import Rule30.DoubleRelayFramePairPreserve

/-!
The X mode at the first remainder meets two separate Y literals.
Their physical sign determines the low bit received by the ordinary
credit strip. The later detector therefore depends on both banks.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Fixed (Bits)
open Wire (At Tape site flow)

def primer (xs bs : Bits) := bank .turn xs 1++(.leave::bank .debit bs 1)
def center (bs : Bits) (b l : Bool) :=
  (Task.bias b l).record++Frame.deck (Frame.suffix bs)
def setup (a w : Nat) := 2^a+2^w-1
def age (xs ys : Bits) := 143*setup xs.length (high ys).length

theorem form (xs bs : Bits) (b l : Bool) :
    deck xs bs b l=tape (primer xs bs)++center bs b l := by
  simp [deck,tape,start,primer,center]

theorem lead (xs bs : Bits) :
    (primer xs bs).length=setup xs.length bs.length ∧ send (primer xs bs) false=low (value xs) := by
  have h := many .turn xs 1
  have a := many .debit bs 1
  rw [Nat.mul_one] at a h
  have u := bankSize .turn xs 1
  have t := bankSize .debit bs 1
  rw [Nat.one_mul] at u t
  rw [primer,List.length_append,List.length_cons,(combined _ _ _).1,(transfer h false 0).2,send]
  exact ⟨by unfold setup;omega,(collect a (low (value xs)) 0 0).2⟩

variable {m : Nat} {x : Row} {q b l : Bool} {bs : Bits}

theorem readyBias (xs ys : Bits) :
    At (digits xs ys) (run (encoder.row (pack xs ys)) (age xs ys))
      (center (high ys) (nextBit ys) (bit ys)) (low (value xs)) := by
  have a := ready xs ys
  rw [payload,form] at a
  have h := walk a
  rw [(lead _ _).1,(lead _ _).2] at h
  rw [row]
  exact h

theorem lowAt (h : At m x (center bs b l) q) :
    At m (run x 104) (Fixed.digit l::Frame.trigger b bs) q := by
  rw [center,Task.record,List.append_assoc] at h
  have a := consume h
  rw [clear _ _ q] at a
  have d := a.copy.copy
  rw [←run_add,←run_add] at d
  exact d

theorem highAt (h : At m x (center bs b l) q) :
    At m (run x 117) (Frame.trigger b bs) (mix l q) := by
  have a := (lowAt h).next
  rw [←run_add,Frame.command] at a
  exact a

theorem operation (h : At m x (center bs b l) q) :
    At m (run x 130) (Frame.opening bs) (mix b (mix l q)) := by
  have a := (highAt h).next
  rw [←run_add,Frame.command] at a
  exact a

theorem measure (h : At m x (center bs b l) q) :
    let s := Frame.head m bs
    let r := mix b (mix l q)
    x s=q ∧ run x 104 (s-90)=l ∧ run x 117 (s-99)=b ∧ run x 117 (s-81)=mix l q ∧
      run x 128 (s-88)=r ∧ run x 130 (s-90)=r ∧ run x 143 (s-99)=r := by
  have d := Frame.position m b bs
  have v := h.bit
  rw [center,List.length_append,cost] at v
  have a := (lowAt h).mark
  have w := (highAt h).mark
  have t := (highAt h).bit
  have g := (highAt h).wrote
  have p := (operation h).bit
  have z := (operation h).copy.bit
  have f : site m (Fixed.digit l::Frame.trigger b bs).length-18=Frame.head m bs-90 := by
    have e := d.2.1
    rw [List.length_cons]
    unfold site Window.center at *
    omega
  rw [Wire.high,f,show decide (2≤(Fixed.digit l).val)=l by cases l <;> rfl] at a
  rw [Wire.high,←Frame.trigger,d.2.1,show Frame.head m bs-81-18=Frame.head m bs-99 by omega,
    show decide (2≤(Fixed.digit b).val)=b by cases b <;> rfl] at w
  rw [d.2.1] at t
  rw [Wire.sign,←Frame.trigger,d.2.1,←run_add,
    show Frame.head m bs-81-7=Frame.head m bs-88 by omega,Frame.command] at g
  rw [d.2.2.1] at p
  rw [←run_add,d.2.2.2] at z
  exact ⟨v,a,w,t,g,p,z⟩

theorem contact (xs ys : Bits) :
    let m := digits xs ys
    let x := encoder.row (pack xs ys)
    let s := Frame.head m (high ys)
    let t := age xs ys
    let q := low (value xs)
    let r := carried (value xs) (nextBit ys) (bit ys)
    run x t s=q ∧ run x (t+104) (s-90)=bit ys ∧ run x (t+117) (s-99)=nextBit ys ∧
    run x (t+117) (s-81)=mix (bit ys) q ∧ run x (t+128) (s-88)=r ∧
    run x (t+130) (s-90)=r ∧ run x (t+143) (s-99)=r ∧
    Frame.Branch m (run x (t+130)) (high ys) r := by
  have a := readyBias xs ys
  have h := measure a
  have v := Frame.branch (canonical ys) (operation a)
  dsimp only
  simp only [run_add]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,v⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
