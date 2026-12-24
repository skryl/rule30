import Rule30.LampStopCarrier29RailLockFrame

/-! Give the finite Boolean tests their physical meaning.
The only way past a rejected branch is to lose period 58.
A completed track supplies the very same 58-tick boundary up to phase. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

variable {x : Row} {i : Int} {s : Face} {w t k d z : Nat}

theorem blocked (g : dead k s=true) (q : Seen x i s) (c : Strip x i w) :
    w≤k ∧ ¬Short x (i-↑w) := by
  induction k generalizing w x i s with
  | zero =>
    simp only [dead,Bool.and_eq_true,Bool.not_eq_true'] at g
    cases w with
    | zero => simpa using q.long g.1
    | succ w => rw [q.closed c.first] at g; simp at g
  | succ k ih =>
    rw [dead,Bool.and_eq_true] at g
    cases w with
    | zero => simpa using q.long (by simpa using g.1)
    | succ w =>
      have j := g.2
      rw [q.closed c.first,Bool.not_true,Bool.false_or,Bool.and_eq_true] at j
      have a : dead k (next s (x (i-1)))=true := by
        cases x (i-1)
        · exact j.1
        exact j.2
      have v := ih a (q.output c.first) c.tail
      rw [show i-↑(w+1:Nat)=i-1-↑w by omega]
      exact ⟨Nat.succ_le_succ v.1,v.2⟩

def Word (x : Row) (i : Int) (d z : Nat) := ∀j<d,x (i-1-↑j)=z.testBit j

theorem Word.cons (b : x (i-1)=z.testBit 0) (u : Word x (i-1) d (z >>> 1)) :
    Word x i (d+1) z := by
  intro j l
  cases j with
  | zero => simpa using b
  | succ j =>
    have h := u j (by omega)
    rw [Nat.testBit_shiftRight,Nat.add_comm 1] at h
    rw [show i-1-↑(j+1:Nat)=i-1-1-↑j by omega]
    exact h

theorem follow (g : track d z s=true) (q : Seen x i s) (c : Strip x i w) :
    (w≤590+d ∧ ¬Short x (i-↑w)) ∨
      (d≤w ∧ Word x i d z ∧ Seen x (i-↑d) rotated) := by
  induction d generalizing i s z w with
  | zero =>
    simp only [track,decide_eq_true_eq] at g
    subst s
    exact Or.inr ⟨Nat.zero_le _,fun _ l => by omega,by simpa⟩
  | succ d ih =>
    simp only [track,Bool.and_eq_true] at g
    cases w with
    | zero =>
      left
      simpa using q.long (by simpa using g.1.1.1)
    | succ w =>
      have v := q.output c.first
      rw [show i-↑(w+1:Nat)=i-1-↑w by omega,show i-↑(d+1:Nat)=i-1-↑d by omega]
      by_cases h : x (i-1)=z.testBit 0
      · rw [h] at v
        rcases ih g.2 v c.tail with ⟨l,r⟩|⟨l,u,j⟩
        · exact Or.inl ⟨by omega,r⟩
        exact Or.inr ⟨by omega,u.cons h,j⟩
      have e : x (i-1)=(!(z.testBit 0)) := by
        exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ h
      rw [e] at v
      have a := blocked g.1.2 v c.tail
      exact Or.inl ⟨by omega,a.2⟩

theorem align (q : Seen x i rotated) : Seen (frame x 49) i first := by
  constructor
  · intro j h
    have r := Nat.pow_le_pow_right (by decide : 0<2) h
    exact Prod.ext (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : first.high<2^58) r))
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : first.any<2^58) r))
  intro j
  have y : ∀r : Fin 58,read rotated ((49+r.val)%58)=read first r.val := by decide +kernel
  have e := y ⟨j%58,by omega⟩
  change read rotated ((49+j%58)%58)=_ at e
  rw [show (49+j%58)%58=(49+j)%58 by omega] at e
  rw [show port (frame x 49) i j=port x i (49+j) by simp only [port,Ruler.add],q.shows]
  exact e

theorem Strip.after (c : Strip x i w) (t : Nat) : Strip (frame x t) i w := by
  intro j l n
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc]
  exact c j l _

theorem Short.after (c : Short x i) (t : Nat) : Short (frame x t) i := by
  intro j
  have h := c (t+j)
  simp only [port, Nat.add_assoc,Ruler.add] at h ⊢
  exact h

end Rule30.LampStop.Carrier29.RailLock
