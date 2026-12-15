import Rule30.DoubleLiveRouteClock

/-!
The second bead of slot 9n+5 is free in the switched layout. No match
can use it. This channel carries a bounded-window code for arbitrary
finite control, without delaying a test or changing the literal alarm.
-/
namespace Rule30.Double.Live.Route.Clock

def track (a : Train) (y : Nat) : Train := fun k =>
  if k%9=5 then a (k/9) else Switched.trainY y k

/-- The control track is invisible to all tests, for arbitrary contents. -/
theorem free (a : Train) (p : Program) (x y k : Nat) :
    matchAt (Switched.trainX p x) (track a y) k ↔
      matchAt (Switched.trainX p x) (Switched.trainY y) k := by
  obtain ⟨n,i,l,rfl⟩ : ∃ n i, i<9 ∧ k=9*n+i := ⟨k/9,k%9,by omega,by omega⟩
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [matchAt,track,Switched.trainX,Switched.trainY,Nat.add_assoc,
      Nat.mul_add_div (m:=9) (by decide),Nat.mul_add_mod,unary] <;> omega

theorem report {z : Row} (a : Train) (p : Program) (x y t : Nat)
    (h : Fits z (Switched.trainX p x) (track a y)) :
    alarm.fires (run z t) ↔ t=date x y ∧ p (min x y) (compare x y)=true := by
  rw [event h]
  simp only [free,Switched.same,slot,date]
  constructor
  · rintro ⟨n,rfl,rfl,q⟩
    exact ⟨rfl,q⟩
  rintro ⟨rfl,q⟩
  exact ⟨_,rfl,rfl,q⟩

variable {m : Nat} (next : Phase m → Phase m) (q : Phase m)

/-- Both words have finite support. The phase stream shares the Y bound
plus a constant depending only on the number of control states. -/
def job (p : Program) (x y w : Nat) : Job where
  b := Switched.trainX p x
  c := track (stream next q y) y
  bound := 9*(x+y+2*span m+1)
  word := w
  stopB k l := Switched.stopX p x k (by omega)
  stopC k l := by
    rw [track,Switched.stopY y k (by omega)]
    split
    · exact decide_eq_false (by omega)
    rfl

def samples (z : Row) : Train := fun i => !run z (64*(9*i+5)+59) 0

def phase (z : Row) : Phase m := decode next (samples z)

variable {z w : Row} {b c d e : Train}

/-- The observation uses only the current row. Its implementation by
bounded cone evaluation is independent of the absolute time. -/
theorem phase_at {y : Nat} (h : Fits z b (track (stream next q y) y))
    (n : Nat) (a : n≤y) :
    phase next (run z (576*n))=iterateSource next q n := by
  have f : samples (run z (576*n))=drop (stream next q y) n := by
    funext i
    rw [samples,← run_add,show 576*n+(64*(9*i+5)+59)=64*(9*(n+i)+5)+59 by omega,
      h.emit,level_c,track,if_pos (by omega),show (9*(n+i)+5)/9=n+i by omega,
      Bool.not_not,drop]
  rw [phase,f,correct next q n y a]

def radius (m : Nat) := 64*(9*(2*span m)+5)+59

private theorem levels {R : Nat} (h : Fits z b c) (f : Fits w d e)
    (same : ∀ i : Nat, i≤R → z (-↑i)=w (-↑i)) (t j : Nat) (l : t+j≤R) :
    west (level b c) j t=west (level d e) j t := by
  induction t generalizing j with
  | zero => exact ((h j).symm.trans (same j (by omega))).trans (f j)
  | succ t ih =>
    cases j with
    | zero =>
      have u := ih 1 (by omega)
      have v := ih 0 (by omega)
      simp only [west] at u v ⊢
      rw [v] at u
      exact Bool.xor_left_inj.mp u
    | succ j =>
      have u := ih (j+2) (by omega)
      rw [west,west,ih (j+1) (by omega),ih j (by omega)] at u
      exact Bool.xor_left_inj.mp u

/-- The entire phase is determined by a single present western window.
The radius is independent of both register values and the control table. -/
theorem phase_local (h : Fits z b c) (f : Fits w d e)
    (same : ∀ i : Nat, i≤radius m → z (-↑i)=w (-↑i)) :
    phase next z=phase next w := by
  apply local_decode
  intro i l
  rw [samples,samples,h.emit,f.emit]
  exact congrArg Bool.not (levels h f same _ 0 (by unfold radius;omega))

end Rule30.Double.Live.Route.Clock
