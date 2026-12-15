import Rule30.WatchHeadCanalTwo

/-! For a clock with an eventually blank upper ray, dropping an
odd factor from the rate preserves all tap positions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Odd
open Fast (Clock)
open Ruler (frame)

def Blank (x : Row) := ∃ b, ∀ i>b, x i=false

variable {x : Row} {i : Int} {q : Nat}

theorem upper (h : Blank x) (t : Nat) : ∃ b, ∀ j>b, frame x t j=x j := by
  obtain ⟨b,l⟩ := h
  refine ⟨b,?_⟩
  intro j e
  induction t generalizing j with
  | zero => rw [Ruler.origin]
  | succ t ih =>
    rw [Two.rule,ih _ e,ih _ (by omega),ih _ (by omega),l _ e,l _ (by omega),l _ (by omega)]
    rfl

theorem multiple (h : Rightmost (frame x q) x i) (k : Nat) :
    Rightmost (frame x (q*(2*k+1))) x i := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let t := q*(2*k+1)
    have a := Ruler.front h t
    have b := Ruler.front h (q+t)
    rw [←Ruler.add] at a b
    rw [show 2*(k+1)+1=1+(1+(2*k+1)) by omega,Nat.mul_add q 1,Nat.mul_add q 1,Nat.mul_one]
    refine ⟨?_,fun j l => (b.2 j l).trans ((a.2 j l).trans (ih.2 j l))⟩
    rw [Bool.eq_not_of_ne b.1,Bool.eq_not_of_ne a.1,Bool.not_not]
    exact ih.1

theorem reduce (h : Blank x) (k : Nat) (g : Rightmost (frame x (q*(2*k+1))) x i) :
    Rightmost (frame x q) x i := by
  have e : frame x q≠x := by
    intro p
    have a (m : Nat) : frame x (q*m)=x := by
      induction m with
      | zero => rw [Nat.mul_zero,Ruler.origin]
      | succ m ih => rw [Nat.mul_succ,Ruler.add,ih,p]
    exact g.1 (congrFun (a _) _)
  obtain ⟨b,a⟩ := upper h q
  obtain ⟨j,v⟩ := exists_rightmost e a
  rw [←(multiple v k).unique g]
  exact v

variable (c : Clock) (h : Blank c.x) (q k : Nat) (e : c.P=q*(2*k+1))

include h e

theorem fold (j : Nat) : Rightmost (frame c.x (q*2^j)) c.x (c.tap j) := by
  apply reduce h k
  have r := c.change j
  rw [Clock.row,e,Nat.mul_right_comm] at r
  exact r

def clock (h : Blank c.x) (e : c.P=q*(2*k+1)) : Clock where
  x := c.x
  d := c.d
  P := q
  E := c.E
  B := c.distance
  H := by
    intro j l
    have v := fold c h q k e 0
    rw [Nat.pow_zero,Nat.mul_one] at v
    have start : c.tap 0<c.d := by
      have w := (c.change 0).1
      rw [Clock.row,Nat.pow_zero,Nat.mul_one] at w
      exact Int.lt_of_not_ge (fun u => w (c.H _ u))
    exact v.2 j (by omega)
  L j := (fold c h q k e j).1

theorem tap (j : Nat) : (clock c q k h e).tap j=c.tap j :=
  ((clock c q k h e).change j).unique (fold c h q k e j)

omit e in
theorem one (v : c.P=1*(2*k+1)) (i : Int) (l : c.d<i) : c.x i=false := by
  have a := (clock c 1 k h v).H (i-1) (by change i-1≥c.d;omega)
  change frame c.x (0+1) (i-1)=c.x (i-1) at a
  rw [Two.rule,Ruler.origin,show i-1+1=i by omega] at a
  exact (show ∀ a b c : Bool, localRule a b c=a → b=false by decide) _ _ _ a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Odd
