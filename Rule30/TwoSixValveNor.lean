import Rule30.TwoSixValveArchive

/-!
One primitive. On strictly positive carries of the preceding tap
compare two simultaneous raw cells and stop at the first equality.
The source stays physically intact. Neither a source value nor an
arrival date is an argument of the instruction.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Track (Line Found)
open Archive (Flight)
abbrev cell := Pipe.input

def Send (s : Board) (z : Line) (i j a b : Nat) :=
  ∃ k, Flight s z a i j k ∧ b=a+k

def gap (x y : Bool) : Nat := if x=y then 2 else 1

structure Result (s : Board) (i j a b : Nat) : Prop where
  time : b=a+2^i*gap (cell s a i) (cell s a j)
  wire : cell s b i=cell s a j
  old : ∀ l, l<i → cell s b l=cell s a l

variable {s : Board} {z : Line} {n i j a b c : Nat}

theorem send (h : Calibrated s) (f : Found s n z)
    (x : i<n) (y : j<i) (a : Nat) : ∃ b, Send s z i j a b :=
  ⟨_,_,Archive.first h f x y a,rfl⟩

theorem Send.unique (e : Send s z i j a b) (d : Send s z i j a c) : b=c := by
  obtain ⟨_,r,rfl⟩ := e
  obtain ⟨_,t,rfl⟩ := d
  rw [Track.First.unique r t]

theorem Send.result (h : Calibrated s) (f : Found s n z)
    (x : i<n) (y : j<i) (e : Send s z i j a b) : Result s i j a b := by
  obtain ⟨k,g,rfl⟩ := e
  obtain ⟨p,q⟩ := g.transfer h f x y
  exact ⟨congrArg (a+·) (g.exact h f x y),by unfold cell;rw [Pipe.read h,Pipe.read h,p],
    fun l t => by unfold cell;rw [Pipe.read h,Pipe.read h,q l t]⟩

theorem Result.bound (e : Result s i j a b) :
    a+2^i≤b ∧ b≤a+2*2^i := by
  rw [e.time,gap]
  split <;> omega

theorem Result.later (e : Result s i j a b) : a<b := by
  have := e.bound
  have := Nat.two_pow_pos i
  omega

/-- The next ray has twice the antiperiod. Its two relevant
elapsed times represent opposite phases. -/
theorem response (h : Calibrated s) (a i : Nat) (flag : Bool) :
    cell s (a+2^i*(if flag then 6 else 4)) (i+1)=(cell s a (i+1) ^^ flag) := by
  have p (k : Nat) : cell s (k+2^(i+1)) (i+1)= !(cell s k (i+1)) := Archive.inverted h k (i+1)
  cases flag with
  | false =>
    change cell s (a+2^i*4) (i+1)=_
    rw [show a+2^i*4=a+2^(i+1)+2^(i+1) by rw [Nat.pow_succ];omega,p,p]
    simp
  | true =>
    change cell s (a+2^i*6) (i+1)=_
    rw [show a+2^i*6=a+2^(i+1)+2^(i+1)+2^(i+1) by rw [Nat.pow_succ];omega,p,p,p]
    simp

end Rule30.Two.Six.Valve.Nor
