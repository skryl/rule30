import Rule30.DoubleRelayWireRead

/-!
Local zero observations need no scan of the tape. For Y use the
guarded PC, the current digit high cell and the next one. X is tested
at either of its two labels by the same high cell, reached at different
phases of the positive record.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Recurrent

def high (x : Row) (s : Int) := x (s-18)
def later (x : Row) (s : Int) := run x 13 (s-27)
def testY (x : Row) (s : Int) := !high x s || (!x s && !later x s)
def sign (x : Row) (s : Int) := run x 11 (s-7)

variable {m a n p : Nat} {ds : Tape} {q : Bool} {x : Row} {d : OutPort.Digit}

theorem At.bit (h : At m x ds q) : x (site m ds.length)=q := by
  simpa only [view,localRow,Int.zero_add] using h.gate

theorem At.mark (h : At m x (d::ds) q) :
    high x (site m (d::ds).length)=decide (2≤d.val) := by
  have g := h.opened
  rw [OutPort.opened,view,localRow,show -18+site m (d::ds).length=site m (d::ds).length-18 by omega] at g
  unfold high
  rw [← g]
  cases x (site m (d::ds).length-18) <;> cases localRow m (d::ds).length x (-13) <;> rfl

theorem At.ahead {e : OutPort.Digit} (h : At m x (d::e::ds) q) :
    later x (site m (d::e::ds).length)=decide (2≤e.val) := by
  rw [← h.next.mark,high,later]
  congr 1;unfold site Window.center;rw [List.length_cons];omega

theorem At.wrote (h : At m x (d::ds) q) :
    sign x (site m (d::ds).length)=OutPort.sign d q := by
  have g := h.live.read.2.2.high
  rw [h.gate,OutPort.close,view,focus] at g
  rw [sign,←g]
  congr 1;omega

theorem At.markX (h : At m x (tail a p) q) :
    high x (site m (tail a p).length)=decide (a=0) := by
  cases a with
  | zero => rw [tail] at h ⊢;rw [h.mark];rfl
  | succ a => rw [Wire.next] at h ⊢;rw [h.mark];rfl

theorem At.firstX (h : At m x (bank a 0 p) q) :
    later x (site m (bank a 0 p).length)=decide (a=0) := by
  rw [← h.enter.markX,later,high,head,List.length_cons]
  congr 1;unfold site Window.center;omega

theorem At.zeroY (h : At m x (bank a n p) q) :
    testY x (site m (bank a n p).length)=decide ((Wire.live a q n).y=0) := by
  rw [testY,h.bit]
  cases n with
  | zero => rw [head] at h ⊢;rw [h.mark];rfl
  | succ n =>
    cases n with
    | zero =>
      rw [front,head] at h ⊢
      rw [h.mark,h.ahead]
      cases q <;> rfl
    | succ n =>
      rw [front,front] at h ⊢
      rw [h.mark,h.ahead]
      have e : (Wire.live a q (n+1+1)).y≠0 := by
        rw [Wire.live];split <;> simp <;> omega
      rw [decide_eq_false e];cases q <;> rfl

theorem At.wire (h : At m x (tail (a+1) p) q) :
    let s := site m (tail (a+1) p).length
    sign x s=q ∧ run x 13 (s-9)=sign x s ∧
      Wire.read m (run x 13) 0=begin a (sign x s).toNat ∧
      Live m (begin a (sign x s).toNat) (run x 13) := by
  have e : sign x (site m (tail (a+1) p).length)=q := by
    rw [Wire.next] at h ⊢;rw [h.wrote,Wire.copy]
  have g := h.proceed
  have u : site m (tail (a+1) p).length-9=site m (bank a 1 p).length := by
    rw [Wire.next,List.length_cons];unfold site Window.center;omega
  simp only [e,u,g.bit]
  have l : Live m (begin a q.toNat) (run x 13) := by rw [←register];exact .scan g
  exact ⟨True.intro,True.intro,l.read g.bounded,l⟩

end Rule30.Two.Feedback.Five.Watch.Wire
