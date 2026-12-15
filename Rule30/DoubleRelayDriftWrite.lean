import Rule30.DoubleRelayDriftRead

/-!
Physical arithmetic on the original bank. At each enabled test a
single edit shortens X to zero and replaces INC by hold. Without
the edit both output bits are loaded by the next controller. The
uncut register also admits an all-precision reading on every phase.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
open Ruler Packet Arithmetic

variable {x : Row} {q r s : Nat}

theorem Flow.zero (h : Flow x r q) : center x q 20=decide (r=0) := by
  cases r
  · exact h.mark
  exact h.blank _ (by decide) (by unfold Split.line;omega)

theorem Flow.shorten (h : Flow x r q) (lt : s<r) :
    Flow (Recurrent.toggle x (site s q)) s q := by
  constructor
  · intro j hj
    rw [Recurrent.toggle,if_neg (by omega),h.west _ (by unfold site Split.line at *;omega)]
  have a : x (site s q)=false :=
    h.blank (Split.line s) (by unfold Split.line;omega) (by unfold Split.line;omega)
  rw [Recurrent.toggle,if_pos rfl,a]
  rfl

theorem Flow.code (h : Flow x r q) :
    select (center x q)=turn q ∧ raw (center x q)=charge q%4 := by
  have a : select (center x q)=select (base q) := h.prefix _ (by unfold Split.line;omega)
  rw [a,(clock q).1.bits.1,raw,low,high,h.prefix _ (by unfold Split.line;omega),
    h.prefix _ (by unfold Split.line;omega)]
  exact ⟨rfl,(clock q).2⟩

theorem Flow.window (h : Flow x (r+1) q) (p : turn q=true) :
    Has (center x q) (-2) 70 (Contact.window (low (base q)) (high (base q)) false) := by
  have g := (clock q).1
  rw [p] at g
  have w : Has (center x q) (-2) 22 (word true (low (base q)) (high (base q))) := by
    intro i hi
    rw [h.prefix _ (by unfold Split.line;omega),g _ (by omega),
      show ((-2:Int)+↑i+2).toNat=i by omega]
  apply w.append (m:=48)
  intro i hi
  change Nat.testBit 0 i=_
  rw [Nat.zero_testBit,h.blank _ (by omega) (by unfold Split.line;omega)]

theorem revise (x : Row) (q : Nat) :
    center (Recurrent.toggle x (site 0 q)) q=Contact.revise (center x q) true := by
  funext j
  simp only [Contact.revise,if_true,center,Recurrent.toggle,
    show j+↑(span q)=site 0 q ↔ j=20 by unfold site Split.line;omega]

theorem Flow.gate (h : Flow x (r+1) q) (p : turn q=true) (e : Bool) :
    let z := Contact.revise (center x q) e
    frame z 2 20=e ∧ raw (Contact.write z)=(charge q+(!e).toNat)%4 := by
  obtain ⟨_,_,_,t,_,_,a,b⟩ := Contact.gate (h.window p) e
  dsimp only
  rw [raw,a,b,Nat.add_mod,←(clock q).2,raw]
  refine ⟨by simpa using t,?_⟩
  cases low (base q) <;> cases high (base q) <;> cases e <;> decide

theorem Flow.reload (h : Flow x (r+1) q) (p : turn q=true) :
    low (center (run x 256) (q+1))=low (Contact.write (center x q)) ∧
    high (center (run x 256) (q+1))=high (Contact.write (center x q)) := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := Contact.gate (h.window p) false
  change low (Contact.write (center x q))=_ at a
  change high (Contact.write (center x q))=_ at b
  rw [a,b,low,high,h.next.prefix _ (by unfold Split.line;omega),
      h.next.prefix _ (by unfold Split.line;omega)]
  change low (base (q+1))=_ ∧ high (base (q+1))=_
  rw [baseNext,(clock q).1.step.bits.2.1,(clock q).1.step.bits.2.2,p]
  exact ⟨rfl,rfl⟩

theorem Flow.bits (h : Flow x r q) :
    Balance.bits (center x q)=Balance.bits (base q) := by
  funext i
  rw [Balance.bits,Balance.bits,h.prefix _ (by unfold Split.line loc;omega)]

theorem Flow.digits (h : Flow x r q) (w : Nat) :
    (Balance.clock.decode (Balance.wait (256*(q%2))) (Balance.bits (center x q)) w+
      q/2)%2^w=0 := by
  let n := q/2
  let d := 256*(q%2)
  let k := 2^w*n
  have ok : n≤k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)
  have e : base q=frame (Balance.remain n 0) d := by
    rw [Balance.remain,←Ruler.add,base,show span q=512*n+d by unfold span n d;omega]
    rfl
  have f : ∀ j≥Balance.atRay w+1, Balance.load k j=Balance.load 0 j := by
    intro j hj
    rw [show k=0+2^w*n by unfold k;omega,Balance.prior _ _ _ _ (by omega)]
  rw [h.bits,e]
  have g : Balance.clock.decode (Balance.wait d) (Balance.bits (frame (Balance.remain n 0) d)) w=
      (k-n)%2^w := by
    apply Balance.clock.read (Balance.waitLaw d)
    intro i hi
    change Balance.bits _ (Balance.clock.tap i)=
      Balance.wait d (iterate Balance.retreat (k-n) Odometer.blank) _
    rw [Balance.state,Balance.wait,Balance.exact (Balance.loaded _),←Balance.remainOld k n ok]
    rw [Balance.bits,Balance.bits,Balance.remain,Balance.remain,←Ruler.add,←Ruler.add]
    have v := Balance.clock.increasing hi
    rw [Ruler.same f _ (loc (Balance.clock.tap i)) (by unfold Balance.atRay loc;omega)]
  change (Balance.clock.decode (Balance.wait d) _ w+n)%2^w=0
  rw [g,Nat.mod_add_mod,Nat.sub_add_cancel ok]
  simp [k]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
