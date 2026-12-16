import Rule30.FlareInterceptSource

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

variable {m i j : Nat}

theorem repeated (h : 0<m) (i : Nat) :
    state m false (2*i)=beginAt (pairs m) := by
  induction i with
  | zero =>
    rw [state,input,show extra false=[] by rfl,List.append_nil]
    rfl
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega,next,next,ih,
      show pairs m=false::true::pairs (m-1) by
        simpa [Nat.sub_add_cancel h] using pair (m-1)]
    change CTS.next (other (true::pairs (m-1)))=_
    rw [rotate,if_pos rfl,join,←pair]

theorem repeatHead (h : 0<m) (j : Nat) :
    (state m false j).tape.head?=some (decide (j%2=1)) := by
  have t : pairs m=false::true::pairs (m-1) := by
    simpa [Nat.sub_add_cancel h] using pair (m-1)
  by_cases g : j%2=1
  · rw [decide_eq_true g,show j=2*(j/2)+1 by omega,next,repeated h,t]
    rfl
  rw [decide_eq_false g,show j=2*(j/2) by omega,repeated h,t]
  rfl

theorem original (h : j<turn m) :
    (state m true j).tape.head?=some (decide (j%2=1)) := by
  unfold turn at h
  by_cases g : j%2=1
  · rw [decide_eq_true g,show j=2*(j/2)+1 by omega,risingOdd true (by omega)]
    rfl
  rw [decide_eq_false g,show j=2*(j/2) by omega,rising true (by omega)]
  cases m-j/2 with
  | zero => rfl
  | succ i => rfl

theorem rewritten (l : turn m≤j) (h : j<slot m) :
    (state m true j).tape.head?=some (!decide (j%2=1)) := by
  let k := (j-turn m)/2
  have p : k<m := by unfold k;unfold slot at h;unfold turn at *;omega
  by_cases g : j%2=1
  · rw [decide_eq_true g,show j=turn m+2*k by unfold k;unfold turn at *;omega,
      falling (by omega),show m-k=m-(k+1)+1 by omega,pair]
    rfl
  rw [decide_eq_false g,show j=turn m+2*k+1 by unfold k;unfold turn at *;omega,
    fallingOdd (by omega)]
  rfl

theorem heads (h : 0<m) (v : Bool) (j : Nat) (l : v=true → j<slot m) :
    (state m v j).tape.head?=some (read (seed m v) j) := by
  rw [read,transit _ _ _ (fun e => Nat.le_of_lt (l e))]
  cases v
  · simpa using repeatHead h j
  by_cases g : turn m≤j
  · rw [decide_eq_true g]
    simpa using rewritten g (l rfl)
  rw [decide_eq_false g]
  simpa using original (Nat.lt_of_not_ge g)

theorem alive (h : 0<m) (v : Bool) (j : Nat) (l : v=true → j<slot m) :
    ¬CTS.halted (state m v j) := by
  intro z
  have f := heads h v j l
  rw [show (state m v j).tape=[] from z] at f
  contradiction

theorem exactEmpty (h : 0<m) :
    First (fun j => CTS.halted (state m true j)) (slot m) :=
  ⟨by change CTS.halted (state m true (slot m));rw [endState];rfl,fun j l => alive h true j (fun _ => l)⟩

theorem language (h : 0<m) (v : Bool) :
    Halts CTS.next CTS.halted (beginAt (input m v)) ↔ v=true := by
  cases v
  · exact ⟨fun ⟨j,q⟩ => False.elim (alive h false j (by simp) q),by simp⟩
  exact ⟨fun _ => rfl,fun _ => ⟨slot m,(exactEmpty h).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
