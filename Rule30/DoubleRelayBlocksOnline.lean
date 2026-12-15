import Rule30.DoubleRelayBlocksClock

/-!
The transcript is obtained in time order. At every externally
fixed slot boundary only sites j and j−18 can be inspected. One
suffices because header slots and active data slots are disjoint.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (At site)
open Fixed (Bits)

variable {s u v : Flags} {cs : List Clock} {p : Path} {c : Clock} {o : Token}
variable {x : Row} {m : Nat} {q : Bool}

theorem widthIssue (s : Flags) (c : Clock) (b : Bool) :
    (issue s c b).1.tape.length=c.ticks := by
  rcases s with ⟨a,r,t⟩
  cases c <;> cases a <;> cases r <;> cases t <;> rfl

theorem Fits.immediate (e : Fits s c o u) (h : At m x (stream (o::p)) q) :
    issue s c (if c=Clock.header then x (site m (stream (o::p)).length-18) else false)=(o,u) := by
  cases o with
  | hear b =>
    obtain ⟨rfl,t⟩ := e
    have a : At m x (Fixed.digit b::Fixed.digit b::stream p) q := h
    have g := a.mark
    rw [Wire.high,show decide (2≤(Fixed.digit b).val)=b by cases b <;> rfl] at g
    have r : x (site m (stream (Token.hear b::p)).length-18)=b := g
    rw [if_pos rfl,r];exact t
  | idleX | idleY | use =>
    obtain ⟨l,t⟩ := e
    rw [if_neg l];exact t

theorem PathOf.reading (e : PathOf s cs p v) (h : At m x (stream p) q) :
    online cs s x (site m (stream p).length)=history p x (site m (stream p).length) := by
  induction e generalizing x q with
  | nil => rfl
  | @more s u v c cs o p f g ih =>
    have r := f.immediate h
    have z := widthIssue s c (if c=Clock.header then x (site m (stream (o::p)).length-18) else false)
    rw [r] at z
    change o.tape.length=c.ticks at z
    have a : site m (stream (o::p)).length-9*↑o.tape.length=site m (stream p).length := by
      rw [expand,List.length_append];unfold site Window.center;omega
    rw [expand] at h
    simp only [online,history,r,←z,a,ih (consume h)]

theorem timely {bs : Bits} (h : At m x (deck bs) q) :
    online (clock bs.length) (reset true) x (site m (width bs.length))=
      observe x (site m (width bs.length)) bs.length := by
  have g := (runningPath bs true).reading (m:=m) (x:=x) (q:=q) (by rw [configured];exact h)
  rw [configured,length] at g
  rw [observe,controller h];exact g

theorem clocked (w : Bits) :
    let n := (Fixed.high w).length
    let m := width n
    let x := encoder.row w
    let z := begin 0 (value w)
    let reports := online (clock n) (reset true) x (site m m)
    Program z reports (final (tm (value w))) := by
  dsimp only
  have e := timely (supply (Fixed.high w) (Fixed.gate w))
  have a := (binary w).2.1
  rw [row,seed] at a ⊢
  rw [e];exact a

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
