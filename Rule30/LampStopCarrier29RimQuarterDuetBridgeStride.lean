import Rule30.TransitDegree

/-!
Extend the two-ray degree argument in RayPeriod to an arbitrary common
stride. Separate the time series by residue. A change in one series is
the XOR of a whole block of ordinary changes, so the degree estimate
survives the stride. This will permit a factor of 29 in the clock.
-/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Stride
open Transit.Time

def sectionAt (f : Line) (s j : Nat) : Line := fun t => f (j+s*t)

def delta (f : Line) (s j r : Nat) : Line := fun t => f (j+s*t+r) ^^ f (j+s*t)

variable {f : Line} {s j r d : Nat}

theorem accumulate (a : ∀k,Degree (sectionAt (Transit.Time.change f) s k) d) (r : Nat) :
    Degree (delta f s j r) d := by
  induction r with
  | zero =>
    have q : delta f s j 0=fun _ => false := by funext t;simp [delta]
    rw [q]
    exact (show Degree (fun _ => false) 0 from fun _ => rfl).mono (Nat.zero_le _)
  | succ r ih =>
    have q : delta f s j (r+1)=
        sum (sectionAt (Transit.Time.change f) s (j+r)) (delta f s j r) := by
      funext t
      unfold sum sectionAt delta Transit.Time.change
      rw [show j+r+s*t=j+s*t+r by omega,←Nat.add_assoc]
      exact (show ∀u v w : Bool,(u ^^ w)=((u ^^ v) ^^ (v ^^ w)) by decide) _ _ _
    rw [q]
    exact (a _).add ih

theorem integrate (a : ∀k,Degree (sectionAt (Transit.Time.change f) s k) d) (k : Nat) :
    Degree (sectionAt f s k) (d+1) := by
  apply Degree.up
  have q : Transit.Time.change (sectionAt f s k)=delta f s k s := by
    funext t
    rw [Transit.Time.change,sectionAt,Nat.mul_succ,←Nat.add_assoc]
    rfl
  rw [q]
  exact accumulate a s

/-- Coordinates are numbered against the direction of the moving frame.
Rays zero and one are supplied. All further rays satisfy Rule 30. -/
def Follows (v : Nat → Line) :=
  ∀i,Transit.Time.change (v (i+2))=join (v (i+1)) (v i)

structure Ready (v : Nat → Line) (s m h reserve : Nat) : Prop where
  repeats : ∀i≤m+1,∀k,Repeat (sectionAt (v i) s k) (2^h)
  low : ∃d,d+reserve<2^h ∧ ∀k,Degree (sectionAt (v (m+1)) s k) d

variable {v : Nat → Line} {m h : Nat}

theorem Ready.pair (a : Ready v s m h (r+1)) (e : Follows v) :
    Ready v s (m+2) (h+1) r := by
  have first : ∀k,Degree (sectionAt (v (m+2)) s k) (2^h) := by
    have p : ∀k,Degree (sectionAt (Transit.Time.change (v (m+2))) s k) (2^h-1) := by
      intro k
      rw [e]
      exact ((a.repeats _ (by omega : m+1≤m+1) k).or (a.repeats m (by omega) k)).cap
    intro k
    have t := integrate p k
    rw [show 2^h-1+1=2^h by have := Nat.two_pow_pos h;omega] at t
    exact t
  obtain ⟨d,l,g⟩ := a.low
  have next : ∀k,Degree (sectionAt (v (m+2+1)) s k) (2^h+d+1) := by
    apply integrate
    intro k
    rw [show m+2+1=m+1+2 by omega,e]
    exact (first k).or (g k)
  refine ⟨?_,_,by rw [Nat.pow_succ];omega,next⟩
  intro i b k
  by_cases q : i=m+2+1
  · subst i
    exact (next k).period (by rw [Nat.pow_succ];omega)
  by_cases p : i=m+2
  · subst i
    exact (first k).period (by rw [Nat.pow_succ];omega)
  intro t
  have w := a.repeats i (by omega) k
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,w,w]

theorem Ready.extend (k : Nat) (a : Ready v s m h (r+k)) (e : Follows v) :
    Ready v s (m+2*k) (h+k) r := by
  induction k generalizing m h with
  | zero => simpa using a
  | succ k ih =>
    rw [←Nat.add_assoc] at a
    have b := ih (a.pair e)
    rw [show m+2+2*k=m+2*(k+1) by omega,show h+1+k=h+(k+1) by omega] at b
    exact b

theorem Ready.shift (a : Ready v s m h r) (i : Nat) (l : i≤m+1) (t : Nat) :
    v i (s*2^h+t)=v i t := by
  have z := a.repeats i l t 0
  rw [sectionAt,sectionAt,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.add_comm] at z
  exact z

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Stride
