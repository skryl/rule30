import Rule30.ForwardLoomBobbinAction

/-! On paths of length n, any 5^n successive differences along FIFO
actions annihilate every function with values in the five phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act)
set_option Elab.async false

abbrev Field := Tape → Digit

def diff (u : Tape) (f : Field) (s : Tape) := f (act u s) - f s

def Small (n : Nat) : Nat → Field → Prop
  | 0, f => ∀s : Tape, s.length=n → f s=0
  | k+1, f => ∀u, Small n k (diff u f)

variable {n k : Nat} {f g : Field}

theorem Small.zero (n k : Nat) : Small n k (fun _ => 0) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k h => exact fun _ => h

theorem Small.congr (h : Small n k f) (eq : ∀s : Tape,s.length=n → f s=g s) :
    Small n k g := by
  induction k generalizing f g with
  | zero => exact fun s l => (eq s l).symm.trans (h s l)
  | succ k ih =>
    intro u
    exact ih (h u) (fun s l => by rw [diff,diff,eq s l,eq _ ((Action.length u s).trans l)])

theorem Small.add (h : Small n k f) (e : Small n k g) :
    Small n k (fun s => f s+g s) := by
  induction k generalizing f g with
  | zero => exact fun s l => by change f s+g s=0;rw [h s l,e s l];rfl
  | succ k ih =>
    intro u
    refine (ih (h u) (e u)).congr ?_
    intro s _
    exact (show ∀a b c d : Digit,a-b+(c-d)=a+c-(b+d) by decide) _ _ _ _

theorem Small.neg (h : Small n k f) : Small n k (fun s => 0-f s) := by
  induction k generalizing f with
  | zero => exact fun s l => by change 0-f s=0;rw [h s l];rfl
  | succ k ih =>
    intro u
    refine (ih (h u)).congr ?_
    intro s _
    exact (show ∀a b : Digit,0-(a-b)=(0-a)-(0-b) by decide) _ _

theorem Small.weaken (h : Small n k f) : Small n (k+1) f := by
  induction k generalizing f with
  | zero =>
    intro u s l
    rw [diff,h s l,h _ ((Action.length u s).trans l)];rfl
  | succ k ih => exact fun u => ih (h u)

theorem Small.pre (h : Small n k f) (w : Tape) :
    Small n k (fun s => f (act w s)) := by
  cases k with
  | zero => exact fun s l => h _ ((Action.length w s).trans l)
  | succ k =>
    refine (h.add (h w).weaken).congr ?_
    exact fun s _ => (show ∀a b : Digit,a+(b-a)=b by decide) _ _

def lastDiff (f : Field) (s : Tape) : Digit :=
  match s.reverse with
  | [] => 0
  | i::ys => f (ys.reverse++[i+1]) - f (ys.reverse++[i])

theorem lastDiff.eval (f : Field) (s : Tape) (i : Digit) :
    lastDiff f (s++[i])=f (s++[i+1])-f (s++[i]) := by
  simp [lastDiff]

theorem lastDiff.comm (f : Field) (w s : Tape) (i : Digit) :
    lastDiff (diff w f) (s++[i])=diff w (lastDiff f) (s++[i]) := by
  rw [eval,diff,diff,diff,Action.last,Action.last,eval,eval]
  rw [(show ∀a b : Digit,a+1+b=a+b+1 by decide) i]
  exact (show ∀a b c d : Digit,a-b-(c-d)=a-c-(b-d) by decide) _ _ _ _

theorem lastDiff.five (f : Field) (s : Tape) (i : Digit) :
    lastDiff (lastDiff (lastDiff (lastDiff (lastDiff f)))) (s++[i])=0 := by
  let a (j : Digit) := f (s++[j])
  let d (b : Digit → Digit) (j : Digit) := b (j+1)-b j
  have e (b : Digit → Digit) (j : Digit) : d (d (d (d (d b)))) j=0 := by
    have x : j+1+1+1+1+1=j := by decide +revert
    simp only [d,x]
    generalize b j=u, b (j+1)=v, b (j+1+1)=w, b (j+1+1+1)=y, b (j+1+1+1+1)=z
    decide +revert +kernel
  simp only [eval]
  exact e a i

theorem lastDiff.flat (h : Small (n+1) 0 (lastDiff f)) (s : Tape) (l : s.length=n)
    (i : Digit) : f (s++[0])=f (s++[i]) := by
  have step (j : Digit) : f (s++[j])=f (s++[j+1]) := by
    have g := h (s++[j]) (by simp [l])
    rw [eval] at g
    exact (show ∀a b : Digit,b-a=0 → a=b by decide) _ _ g
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases a with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact step 0
  · exact (step 0).trans (step 1)
  · exact ((step 0).trans (step 1)).trans (step 2)
  · exact (((step 0).trans (step 1)).trans (step 2)).trans (step 3)

theorem liftLast (a : Small n k g)
    (e : ∀s : Tape,s.length=n → ∀i : Digit,g s=f (s++[i])) :
    Small (n+1) k f := by
  induction k generalizing f g with
  | zero =>
    intro t l
    obtain ⟨s,i,rfl,v⟩ := Action.split l
    exact (e s v i).symm.trans (a s v)
  | succ k ih =>
    intro u
    refine ih (a u) ?_
    intro s l i
    rw [diff,diff,Action.last,e s l,e _ ((Action.length u s).trans l)]

theorem oneMore (base : ∀g,Small n (5^n) g)
    (a : Small (n+1) k (lastDiff f)) : Small (n+1) (5^n+k) f := by
  induction k generalizing f with
  | zero => exact liftLast (base (fun s => f (s++[0]))) (lastDiff.flat a)
  | succ k ih =>
    intro w
    refine ih ((a w).congr ?_)
    intro s l
    obtain ⟨t,i,rfl,_⟩ := Action.split l
    exact (lastDiff.comm _ _ _ _).symm

theorem finite (n : Nat) (f : Field) : Small n (5^n) f := by
  induction n generalizing f with
  | zero =>
    intro w s l
    rw [List.eq_nil_of_length_eq_zero l,diff,act]
    exact (show ∀a : Digit,a-a=0 by decide) _
  | succ n ih =>
    have a : Small (n+1) 0 (lastDiff (lastDiff (lastDiff (lastDiff (lastDiff f))))) := by
      intro s l
      obtain ⟨t,i,rfl,_⟩ := Action.split l
      exact lastDiff.five _ _ _
    rw [Nat.pow_succ,show 5^n*5=5^n+(5^n+(5^n+(5^n+(5^n+0)))) by omega]
    exact oneMore ih (oneMore ih (oneMore ih (oneMore ih (oneMore ih a))))

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
