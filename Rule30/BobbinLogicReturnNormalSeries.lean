import Rule30.BobbinLogicReturnNormalInsert

/-! Each adjacent step of the existing central series also kills
fifth powers of elements from the current kernel. Keep track of
the number of refinements for a finite constructor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
open Action (act shift rep)
open Branch (Same Rel Valid Central Level)
set_option Elab.async false

structure Layer (n : Nat) (R S : Rel) : Prop where
  r : Valid n R
  s : Valid n S
  central : Central R S
  fifth : ∀{x}, R x [] → S (rep x 5) []

theorem layer (n k : Nat) : Layer (n+1) (Level n (k+1)) (Level n k) := by
  refine ⟨Branch.levelValid .., Branch.levelValid .., Branch.central n k,?_⟩
  intro x e
  have q : Stack.Countdown.Quiet x n := by
    intro s l
    rw [e.1 _ l,Action.none]
  apply (Branch.levelValid ..).extendsSame
  intro s l
  obtain ⟨t,i,rfl,g⟩ := Action.split l
  have z := Leading.power q g 5
  rw [Action.last,z.1,z.2,Action.none,(show ∀a b : Digit,a+phase 5*b=a by decide)]

def budget : Nat → Nat
  | 0 => 0
  | n+1 => budget n + 5^n

theorem layers (n : Nat) (P : Nat → Rel → Prop) (a : P 0 (fun _ _ => True))
    (step : ∀j R S, Layer n R S → P j R → P (j+1) S) :
    P (budget n) (Same n) := by
  induction n with
  | zero =>
    have e : Same 0=(fun _ _ => True) := by
      funext u v
      exact propext ⟨fun _=>trivial,fun _ s l=>by rw [List.eq_nil_of_length_eq_zero l];rfl⟩
    rw [e];exact a
  | succ n ih =>
    have b := ih (fun j R S h => step j R S ⟨h.r.raise,h.s.raise,h.central,h.fifth⟩)
    rw [←Branch.start] at b
    have go (k j : Nat) (d : P j (Level n k)) : P (j+k) (Level n 0) := by
      induction k generalizing j with
      | zero => exact d
      | succ k hi =>
        rw [show j+k.succ=j+1+k by omega]
        exact hi (j+1) (step _ _ _ (layer n k) d)
    rw [budget,←Branch.finish]
    exact go _ _ b

variable {n : Nat} {R S : Rel} {u v e : Tape}

theorem dropLeft (h : Valid n R) (u v : Tape) :
    R (u++(Action.inv n u++v)) v := by
  simpa only [List.append_assoc,List.nil_append] using h.right (h.erase u) v

theorem cancelLeft (h : Valid n R) (t : Tape) (d : R (t++u) (t++v)) :
    R u v := by
  have a (w : Tape) : R (Action.inv n t++(t++w)) w := by
    simpa only [List.append_assoc,List.nil_append] using h.right (h.remove t) w
  exact h.trans (h.sym (a _)) (h.trans (h.left _ d) (a _))

theorem Layer.slide (l : Layer n R S) (g : R e []) (v : Tape) :
    S (e++v) (v++e) := by
  simpa only [List.append_nil,List.nil_append] using l.central g v

theorem Layer.rem (l : Layer n R S) (g : R e []) (j : Nat) :
    S (rep e j) (rep e (j%5)) := by
  have h := l.s.rep (l.fifth g) (j/5)
  have z : ∀k, rep [] k=[] := by intro k;induction k with
    | zero => rfl
    | succ k ih => rw [rep,ih];rfl
  rw [z,←Action.rep.mul] at h
  have f := l.s.trim h (rep e (j%5))
  rw [←Action.rep.add,Nat.mod_add_div] at f
  exact f

theorem Layer.congr (l : Layer n R S) (g : R e []) {a b : Nat}
    (h : phase a=phase b) : S (rep e a) (rep e b) := by
  have z : a%5=b%5 := congrArg Fin.val h
  exact l.s.trans (l.rem g a) (by rw [z];exact l.s.sym (l.rem g b))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
