import Rule30.BobbinLogicReturnCountdown

/-! A linear combination of the permutations induced by arbitrary
controller segments has no kernel on a finite phase level when its
total coefficient is nonzero modulo five. The proof uses successive
differences in the last coordinate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Leading
open Action (act shift)
set_option Elab.async false

abbrev Terms := List (Digit × Tape)
abbrev Signal := Tape → Digit

def total : Terms → Digit
  | [] => 0
  | (a,_)::xs => a + total xs

/-- Sample before each segment, then advance through it. -/
def mix : Terms → Signal → Signal
  | [], _, _ => 0
  | (a,w)::xs, f, s => a * f s + mix xs f (act w s)

def Zero (n : Nat) (f : Signal) := ∀s : Tape, s.length=n → f s=0

def delta (f : Signal) (s : Tape) :=
  f (s.dropLast ++ [s.getLast?.getD 0 + 1]) - f s

theorem last (f : Signal) (s : Tape) (p : Digit) :
    delta f (s++[p]) = f (s++[p+1]) - f (s++[p]) := by
  rw [delta,List.dropLast_concat,List.getLast?_concat]
  rfl

theorem commute (xs : Terms) (f : Signal) (s : Tape) (p : Digit) :
    mix xs (delta f) (s++[p]) = delta (mix xs f) (s++[p]) := by
  induction xs generalizing s p with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨a,w⟩ := t
    rw [last,mix,mix,mix,last,Action.last,Action.last,ih,last]
    rw [show ∀x y : Digit, x+y+1=x+1+y by decide]
    exact (show ∀a p q u v : Digit,a*(p-q)+(u-v)=(a*p+u)-(a*q+v) by decide) _ _ _ _ _

theorem diff {n : Nat} {xs : Terms} {f : Signal}
    (v : Zero (n+1) (mix xs f)) : Zero (n+1) (mix xs (delta f)) := by
  intro s l
  obtain ⟨t,p,rfl,h⟩ := Action.split l
  rw [commute,last,v _ (by simp [h]),v _ l]
  rfl

private def pair (a b c : Digit) := (c-b)-(b-a)
private def fourth (a b c d e : Digit) := pair (pair a b c) (pair b c d) (pair c d e)

private theorem five : ∀a b c d e : Digit, fourth b c d e a - fourth a b c d e=0 := by
  decide

theorem vanish (n : Nat) (f : Signal) :
    Zero (n+1) (delta (delta (delta (delta (delta f))))) := by
  intro s l
  obtain ⟨t,p,rfl,_⟩ := Action.split l
  simp only [last, show ∀p : Digit,p+1+1+1+1+1=p by decide]
  exact five (f (t++[p])) (f (t++[p+1])) (f (t++[p+1+1]))
    (f (t++[p+1+1+1])) (f (t++[p+1+1+1+1]))

def base (f : Signal) (s : Tape) := f (s++[0])

theorem constant {n : Nat} {f : Signal} (v : Zero (n+1) (delta f))
    (s : Tape) (l : s.length=n) (p : Digit) : f (s++[p])=base f s := by
  have h (i : Digit) : f (s++[i+1])=f (s++[i]) := by
    have z := v (s++[i]) (by simp [l])
    rw [last] at z
    exact (show ∀a b : Digit,a-b=0 → a=b by decide) _ _ z
  have e : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 :=
    (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) p
  rcases e with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact h 0
  · exact (h 1).trans (h 0)
  · exact (h 2).trans ((h 1).trans (h 0))
  exact (h 3).trans ((h 2).trans ((h 1).trans (h 0)))

theorem lower {n : Nat} {f : Signal} (v : Zero (n+1) (delta f)) (xs : Terms)
    (s : Tape) (l : s.length=n) (p : Digit) : mix xs f (s++[p])=mix xs (base f) s := by
  induction xs generalizing s p with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨a,w⟩ := t
    rw [mix,mix,constant v s l,Action.last,ih _ (by rw [Action.length,l])]

theorem start (xs : Terms) (f : Signal) :
    mix xs f []=total xs*f [] := by
  induction xs with
  | nil => exact (show ∀x : Digit,0=0*x by decide) _
  | cons t xs ih =>
    obtain ⟨a,w⟩ := t
    rw [mix,total,act,ih]
    exact (show ∀a b c : Digit,a*c+b*c=(a+b)*c by decide) _ _ _

theorem faithful {xs : Terms} (h : total xs ≠ 0)
    (n : Nat) (f : Signal) (v : Zero n (mix xs f)) : Zero n f := by
  induction n generalizing f with
  | zero =>
    intro s l
    have a := v [] rfl
    rw [start] at a
    rw [List.eq_nil_of_length_eq_zero l]
    exact (show ∀a b : Digit,a≠0 → a*b=0 → b=0 by decide) _ _ h a
  | succ n ih =>
    have back (g : Signal) (z : Zero (n+1) (mix xs g))
        (d : Zero (n+1) (delta g)) : Zero (n+1) g := by
      have a : Zero n (mix xs (base g)) := by
        intro s l
        rw [←lower d xs s l 0,z _ (by simp [l])]
      intro s l
      obtain ⟨t,p,rfl,b⟩ := Action.split l
      rw [constant d t b]
      exact ih _ a _ b
    exact back _ v (back _ (diff v) (back _ (diff (diff v))
      (back _ (diff (diff (diff v))) (back _ (diff (diff (diff (diff v)))) (vanish n f)))))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Leading
