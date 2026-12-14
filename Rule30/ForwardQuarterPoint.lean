import Rule30.ForwardQuarterPulse

/-!
Any finite nonzero tape has a first changed ray for each of the
periods 1024, 2048, ... . The same ray is first at every later tick.
The location computation can therefore be shared by all shifts of
the initial tape, including programs encoded as finite shifts.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (Through Edge seek found)
open ForwardCarry (Difference)

structure Point (x : Tape) (p u : Nat) : Prop where
  room : 10≤u
  first : Difference (steps x p) x ⟨u-1⟩

def period (i : Nat) := 2^(10+i)
def marker (x : Tape) (f i : Nat) :=
  seek (fun j => steps x (period i) j ^^ x j) 0 (f+2*period i)
def Scale (s : Nat → Nat) (x : Tape) := ∀ i, Point x (period i) (s i)

variable {x : Tape} {p u v t f i j : Nat} {s : Nat → Nat}

theorem commute (x : Tape) (p t : Nat) :
    steps (steps x p) t=steps (steps x t) p := by
  rw [←steps_add,Nat.add_comm,steps_add]

theorem Point.shift (h : Point x p u) (n : Nat) : Point (steps x n) p u :=
  ⟨h.room,by rw [commute];exact h.first.time n⟩

theorem Point.flip (h : Point x p u) (t : Nat) :
    steps (steps x p) t u=(!steps x t u) := by
  have q := (h.first.time t).bit
  have := h.room
  simpa only [ForwardCarry.Gate.site,show u-1+1=u by omega] using q

theorem Point.low (h : Point x p u) (t : Nat) (e : j<u) :
    steps (steps x p) t j=steps x t j := (h.first.time t).before j (show j≤u-1 by omega)

theorem Point.same (h : Point x p u) (t : Nat) :
    pulse (steps x p) u t=pulse x u t := by
  have := h.room
  rw [pulse,pulse,drive,drive,h.low _ (by omega),h.low _ (by omega)]

theorem Point.opposite (h : Point x p u) (t : Nat) :
    four (steps x p) u t=(four x u t).not := by
  simp only [four,h.flip,Four.not]

theorem Point.next (h : Point x p u) (g : Point x (p+p) v) : u<v := by
  have a := g.flip 0
  rw [steps_add] at a
  by_cases w : v<u
  · have l := h.low 0 w
    have m := (h.shift p).low 0 w
    rw [m,l] at a
    exact False.elim ((show ∀ a : Bool, a≠(!a) by decide) _ a)
  by_cases e : v=u
  · subst v
    rw [(h.shift p).flip 0,h.flip 0,Bool.not_not] at a
    exact False.elim ((show ∀ a : Bool, a≠(!a) by decide) _ a)
  omega

theorem positive (i : Nat) : 10+i<period i := Nat.lt_two_pow_self

theorem double (i : Nat) : period (i+1)=period i+period i := by
  rw [period,period,←Nat.add_assoc,Nat.pow_succ,Nat.mul_two]

theorem scale (h : Edge x f) : Scale (marker x f) x := by
  intro i
  let p := period i
  let w := marker x f i
  have l : 10+i<p := positive i
  have endHit : (steps x p (0+(f+2*p)) ^^ x (0+(f+2*p)))=true := by
    rw [Nat.zero_add,(h.march p).bit,h.after _ (by omega)]
    rfl
  obtain ⟨_,_,a,b⟩ := found (fun j => steps x p j ^^ x j) 0 (f+2*p) endHit
  change (steps x p w ^^ x w)=true at a
  change ∀ i, 0≤i → i<w → (steps x p i ^^ x i)=false at b
  have k : 10+i≤w := by
    by_cases e : w<10+i
    · have t := cyclic x 0 (10+i) w e
      rw [Nat.zero_add,steps] at t
      change steps x p w=x w at t
      simp [t] at a
    omega
  change Point x p w
  refine ⟨by omega,?_,?_⟩
  · intro j r
    change j≤w-1 at r
    have t := b j (Nat.zero_le _) (by omega)
    exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ t
  rw [ForwardCarry.Gate.site,show w-1+1=w by omega]
  exact (show ∀ a b : Bool, (a ^^ b)=true → a=(!b) by decide) _ _ a

theorem Scale.shift (h : Scale s x) (t : Nat) : Scale s (steps x t) :=
  fun i => (h i).shift t

theorem Scale.high (h : Scale s x) (i : Nat) :
    Point x (period i+period i) (s (i+1)) := by rw [←double];exact h _

theorem Scale.grow (h : Scale s x) (i : Nat) : s i<s (i+1) :=
  (h i).next (h.high i)

theorem Scale.order (h : Scale s x) (e : i<j) : s i<s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : i=j
    · rw [z];exact h.grow _
    exact Nat.lt_trans (ih (by omega)) (h.grow _)

theorem Scale.unbounded (h : Scale s x) (i : Nat) : i+10≤s i := by
  induction i with
  | zero => exact (h 0).room
  | succ i ih => have := h.grow i;omega

end Rule30.ForwardQuarter
