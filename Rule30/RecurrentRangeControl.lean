import Rule30.RecurrentRangeStart

/-!
Two independent cell tests. Change the data and the next operation
already consumes it. Change the mode and the distant bit eventually
switches between a permanent high and alternating values.
-/
namespace Rule30.Recurrent.Range

variable {x : Row} {a b : Bool}

def checkFirst (a b : Bool) : Prop :=
  let z := Block.travel 16 (toggled a b latch)
  latch<z.len ∧ z.data.testBit mode=a ∧ z.data.testBit latch=(a || b)

theorem controlled : ∀ a b, checkFirst a b := by
  unfold checkFirst
  decide +kernel

set_option maxRecDepth 5000 in
theorem Ready.nextData (h : Ready x a b) :
    event (invert x latch) 1=(a,a || b) := by
  let y := frame (invert x latch) 16
  let z := Block.travel 16 (toggled a b latch)
  have w := ((h.edit latch).travelled 16).2
  have ⟨l,p,q⟩ := controlled a b
  have f : z.data.testBit mode=y mode := by
    rw [←Int.zero_add (mode:Int)]
    exact w _ (Nat.lt_trans (show mode<latch by decide) l)
  have g : z.data.testBit latch=y latch := by
    rw [←Int.zero_add (latch:Int)]
    exact w _ l
  change (y mode,y latch)=(a,a || b)
  rw [←f,←g]
  exact Prod.ext p q

theorem Ready.afterData (h : Ready x a b) (n : Nat) :
    event (invert x latch) (n+1)=(a,a || (b ^^ decide (n%2=1))) := by
  cases n with
  | zero => simpa using h.nextData
  | succ k =>
    have e : ((!b) ^^ decide (k%2=1))=(b ^^ decide ((k+1)%2=1)) := by
      by_cases p : k%2=1
      · simp [p,show (k+1)%2≠1 by omega]
      · simp [p,show (k+1)%2=1 by omega]
    rw [event,show 16*(k+1+1)=32+16*k by omega,frame_add,(h.write.forever k).shows,e]

theorem Ready.afterMode (h : Ready x a b) (n : Nat) :
    event (invert x mode) (146+n)=(!a,(!a) || decide (n%2=0)) := by
  rw [event,show 16*(146+n)=2336+16*n by omega,frame_add,(h.change.forever n).shows]
  by_cases p : n%2=1
  · simp [p,show n%2≠0 by omega]
  · simp [p,show n%2=0 by omega]

end Rule30.Recurrent.Range
