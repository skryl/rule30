import Rule30.DoubleRelayBobbinTrackPostFlashWheelRun
import Rule30.DoubleRelayBobbinTrackPostFlashTwinBridge

/-! A four-port recurrence driven by a generated cyclic-tag singleton.
At each receiver, site 2−13m first reads 00, then receives the payload
nine ticks after the pair begins. An intervention at that last cell
changes every subsequent copy in the autonomous train. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
open Rotor.Front.Pair.Compass.Queue.Flare
open Twin (Film changed)
open Twin.Bridge (row)
open Penta.Bridge (source)
set_option Elab.async false

def test (b e : Bool) : Film :=
  if e then changed (row b) 2776 233702 else run (row b)

theorem station (b e : Bool) : Twin.Record (test b e) 465778 (xor b e) := by
  cases e
  · rw [Bool.xor_false];exact Twin.Bridge.ordinary b
  rw [Bool.xor_true];exact Twin.Bridge.edited b

theorem follow (b e : Bool) {t : Nat} (h : 2776≤t) (u : Nat) :
    test b e (t+u)=run (test b e t) u := by
  cases e
  · exact run_add _ _ _
  simp only [test,if_true,changed,if_neg (show ¬t<2776 by omega),
    if_neg (show ¬t+u<2776 by omega)]
  rw [←run_add,show t+u-2776=t-2776+u by omega]

private theorem installed (b e : Bool) :
    Twin.Ready (test b e 7163) 229303 ∧ test b e 7163 229315=xor b e := by
  have h : Twin.Ready (run (row b) 7163) 229303 :=
    Twin.held (source b) 7163 (-1638)
  have a : run (row b) 7163 229315=b :=
    (Twin.incoming (source b) 7163 (-1638)).trans (Penta.Bridge.result b)
  cases e
  · rw [Bool.xor_false]; exact ⟨h,a⟩
  have r : test b true 7163=
      run (Pin.Passage.witness (row b) 2776 233702) (2776+4387) := by
    rw [run_add,Pin.Passage.splice]
    rfl
  have g (j : Int) (l : j<229315) : test b true 7163 j=run (row b) 7163 j := by
    rw [r,Pin.Passage.west (by omega)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    rw [g j (by omega)]
    exact h.1 _ l
  · rw [←h.2]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases w : i<12
    · rw [Center.word_bit _ _ w,Center.word_bit _ _ w,g _ (by omega)]
    have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt w)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) z),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) z)]
  rw [r,Bool.xor_true]
  have c := Pin.Passage.carries (Twin.Bridge.route b) (Nat.le_refl 4387)
  rw [show (233702:Int)-↑(4387:Nat)=229315 by decide,
      show 2776+4387=7163 by decide,a] at c
  exact c

theorem bound (b e : Bool) :
    Socket (test b e 7217) 229287 .a (!(xor b e)) := by
  obtain ⟨h,d⟩ := installed b e
  have g := enter h.emit
  rw [←run_add,←follow b e (by decide),show (229303:Int)+12=229315 by decide,d] at g
  exact g

/-- The four raw sites of a visit. Polarity agrees with the input in
three slots and is inverted at the second. -/
theorem visit (b e : Bool) (m : Nat) :
    let t := 465778+26*m
    let j := Age.place m
    let v := charge (xor b e) m
    Socket (test b e (t+1)) (j+4) .a v ∧
    Socket (test b e (t+2)) (j+3) .b (!v) ∧
    Socket (test b e (t+6)) (j+1) .c v ∧
    Socket (test b e (t+9)) j .d v := by
  dsimp only
  have g := (bound b e).orbit (17637+m)
  have f : charge (!(xor b e)) (17637+m)=charge (xor b e) m := by
    unfold charge
    rcases (show m%2=0 ∨ m%2=1 by omega) with z|z <;> cases b <;> cases e <;>
      simp [Nat.add_mod,z]
  rw [←follow b e (by decide),show 7217+26*(17637+m)=465778+26*m+1 by omega,
      show (229287:Int)-13*↑(17637+m:Nat)=Age.place m+4 by unfold Age.place;omega,f] at g
  have u := g.advance
  rw [←follow b e (by omega),show Slot.a.ticks=1 by rfl,show Slot.a.west=1 by rfl,
      show Age.place m+4-1=Age.place m+3 by omega,
      show Slot.a.next=.b from rfl, show Slot.a.payload (charge (xor b e) m)=
      (!charge (xor b e) m) from rfl] at u
  have y := u.advance
  rw [←follow b e (by omega),show Slot.b.ticks=4 by rfl,show Slot.b.west=2 by rfl,
      show Age.place m+3-2=Age.place m+1 by omega,show Slot.b.next=.c from rfl,
      show Slot.b.payload (!charge (xor b e) m)=charge (xor b e) m by
        simp [Slot.payload]] at y
  have z := y.advance
  rw [←follow b e (by omega),show Slot.c.ticks=3 by rfl,show Slot.c.west=1 by rfl,
      Int.add_sub_cancel] at z
  exact ⟨g,u,y,z⟩

theorem rewrite (b e : Bool) (m u : Nat) :
    let p := test b e
    let t := 465778+26*m+9
    let j := Age.place m
    run (Copy.flip (p t) j) (26*u) (Age.place (m+u))=
      (!p (465778+26*(m+u)+9) (Age.place (m+u))) := by
  dsimp only
  have h := (visit b e m).2.2.2.causal u
  rw [←follow b e (by omega),show 465778+26*m+9+26*u=465778+26*(m+u)+9 by omega,
      show Age.place m-13*↑u=Age.place (m+u) by unfold Age.place;omega] at h
  exact h.2.trans (congrArg (!·) h.1.symm)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
