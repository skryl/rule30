import Rule30.DoubleRelayBobbinTrackPostFlashWheelLogic
import Rule30.DoubleRelayBobbinTrackPostFlashWheelBridge

/-! Each raw three-bit gate regenerates an entire input triple, on
the same trajectory, every 26 ticks. One diagnostic change to the
last operand suppresses a high and preserves a low. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel.Logic
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false
variable {x : Row} {i j : Int} {a c b q : Bool}

theorem readback (h : Socket x j .d q) :
    Pins (run x 17) (j-10) q (!q) q := by
  let y := run x 17
  have v := h.triple
  have r : word y (j-14) 7=if q then 88 else 40 := v.2
  have z (u : Nat) (l : u<7) : y (j-14+↑u)=(if q then 88 else 40 : Nat).testBit u := by
    rw [←r,Center.word_bit _ _ l]
  have e : Base y (j-10-2) 93 := by
    intro s l
    by_cases d : s<j-14
    · rw [show y s=bit (91+(s-(j-14))) from v.1 s d,
        show 93+(s-(j-10-2))=91+(s-(j-14)) by omega]
    rcases (show s=j-14 ∨ s=j-13 by omega) with g|g
    · rw [show s=j-14+↑(0:Nat) by omega,z _ (by decide),
        show 93+(j-14+↑(0:Nat)-(j-10-2))=91 by omega]
      cases q <;> decide
    rw [show s=j-14+↑(1:Nat) by omega,z _ (by decide),
        show 93+(j-14+↑(1:Nat)-(j-10-2))=92 by omega]
    cases q <;> decide
  change Pins y (j-10) q (!q) q
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · rw [show j-10-2=j-14+↑(2:Nat) by omega,z _ (by decide)]
    cases q <;> decide
  · rw [show j-10-1=j-14+↑(3:Nat) by omega,z _ (by decide)]
    cases q <;> decide
  · rw [show j-10=j-14+↑(4:Nat) by omega,z _ (by decide)]
    cases q <;> decide
  · rw [show j-10+1=j-14+↑(5:Nat) by omega,z _ (by decide)]
    cases q <;> decide
  rw [show j-10+2=j-14+↑(6:Nat) by omega,z _ (by decide)]
  cases q <;> decide

theorem Pins.regenerate (h : Pins x i a c b) :
    let v := a && (c || b)
    Pins (run x 26) (i-13) (!v) v (!v) := by
  have g : Socket (run x 9) (i-3) .d (!(a && (c || b))) := by
    have s := h.gate.advance.advance
    rw [←run_add,←run_add,show i-Slot.b.west-Slot.b.next.west=i-3 by
      rw [show Slot.b.west=2 by decide,show Slot.b.next.west=1 by decide];omega] at s
    exact s
  have r := readback g
  rw [←run_add,show i-3-10=i-13 by omega,Bool.not_not] at r
  exact r

theorem suppressed (h : Pins x i q (!q) q) :
    Socket (run (Copy.flip x (i+2)) 2) i .b false := by
  have r : Pins (Copy.flip x (i+2)) i q (!q) (!q) := by
    rcases h with ⟨w,e,f,v,g,m⟩
    refine ⟨fun j l => ?_,?_,?_,?_,?_,?_⟩
    · rw [Copy.flip,if_neg (by omega)];exact w _ l
    all_goals simp only [Copy.flip,if_neg (show i-2≠i+2 by omega),
        if_neg (show i-1≠i+2 by omega),if_neg (show i≠i+2 by omega),
        if_neg (show i+1≠i+2 by omega),if_true,e,f,v,g,m]
  simpa using r.gate

theorem borrow (b e : Bool) (m : Nat) :
    let q := !charge (xor b e) m
    Pins (test b e (465778+26*m)) (Age.place m+3) q (!q) q := by
  have g := (bound b e).advance.advance.advance
  rw [←run_add,←run_add,←follow b e (by decide)] at g
  have s : Socket (test b e 7225) 229283 .d (!(xor b e)) := by
    change Socket (test b e 7225) 229283 .d (!(!(!(xor b e)))) at g
    rwa [Bool.not_not] at g
  have r := readback (s.orbit (17636+m))
  have f : charge (!(xor b e)) (17636+m)=(!charge (xor b e) m) := by
    unfold charge
    rcases (show m%2=0 ∨ m%2=1 by omega) with z|z <;> cases b <;> cases e <;>
      simp [Nat.add_mod,z]
  rwa [←run_add,←follow b e (by decide),show 7225+(26*(17636+m)+17)=465778+26*m by omega,
    show (229283:Int)-13*↑(17636+m:Nat)-10=Age.place m+3 by unfold Age.place;omega,f] at r


/-- All later B contacts, after an intervention at the last of the
three generated operands. No subsequent edits are needed. -/
theorem veto (b e : Bool) (m n : Nat) :
    let t := 465778+26*m
    let x := test b e t
    let i := Age.place m+3
    let k := Age.place (m+n)+3
    run x (2+26*n) k=charge (!charge (xor b e) m) n ∧
    run (Copy.flip x (i+2)) (2+26*n) k=charge false n := by
  have p := borrow b e m
  have s := (suppressed p).orbit n
  have r := (p.gate.orbit n).bit
  simp only [Bool.not_not,Bool.or_not_self,Bool.and_true] at r
  dsimp only
  rw [run_add,run_add,show Age.place (m+n)+3=Age.place m+3-13*↑n by unfold Age.place;omega]
  exact ⟨r,s.bit⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel.Logic
