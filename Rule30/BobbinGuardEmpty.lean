import Rule30.BobbinGuardCount

/-! Which live tapes share the entire eastern future of empty?
Every extra rank requires one more zero after the leading one. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
set_option Elab.async false

private theorem cancel {d a b : Nat} (l : 0<d) : d*a ∣ d*b ↔ a ∣ b := by
  constructor
  · rintro ⟨k,e⟩
    rw [Nat.mul_assoc] at e
    exact ⟨k,Nat.eq_of_mul_eq_mul_left l e⟩
  rintro ⟨k,rfl⟩
  exact ⟨k,(Nat.mul_assoc ..).symm⟩

theorem emptyMod (c : Clock) (j h : Nat) (v : List Bool) :
    Echo c (j+h) (age j []) (age j v) ↔ 2^h ∣ body v := by
  have e : age j v=age j []+2^(j+1)*body v := by
    rw [age,age,body,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
    congr 1
    omega
  rw [e,repeats,show j+h+1=j+1+h by omega,Nat.pow_add 2 (j+1),
      cancel (Nat.two_pow_pos _)]

private theorem even {h m : Nat} (e : 2^(h+1) ∣ m) : 2 ∣ m :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤h+1 by omega)) e

theorem zerosBefore (h : Nat) (w : List Bool) :
    2^h ∣ body w+1 ↔ ∃ r,w=List.replicate h false++r := by
  induction h generalizing w with
  | zero => simp
  | succ h ih =>
    simp only [List.replicate_succ,List.cons_append]
    cases w with
    | nil =>
      exact iff_of_false (fun e => by have := even e;rw [body] at this;omega)
        (by simp)
    | cons b w =>
      cases b with
      | false =>
        rw [body,show false.toNat=0 from rfl,
          show 1+0+2*body w+1=2*(body w+1) by omega,Nat.pow_succ',
          cancel (by decide),ih]
        simp
      | true =>
        exact iff_of_false (fun e => by
          have := even e;rw [body,show true.toNat=1 from rfl] at this;omega) (by simp)

theorem emptyPattern (c : Clock) (j h : Nat) (v : List Bool) :
    Echo c (j+(h+1)) (age j []) (age j v) ↔
      v=[] ∨ ∃ r,v=true::(List.replicate h false++r) := by
  rw [emptyMod]
  cases v with
  | nil => simp [body]
  | cons b w =>
    cases b with
    | false =>
      exact iff_of_false (fun e => by
        have := even e;rw [body,show false.toNat=0 from rfl] at this;omega) (by simp)
    | true =>
      rw [body,show true.toNat=1 from rfl,
        show 1+1+2*body w=2*(body w+1) by omega,Nat.pow_succ',
        cancel (by decide),zerosBefore]
      simp

theorem commonPast {c : Clock} {r m n : Nat} (l : m≤n) (a : Echo c r m n) :
    ∀ t i,c.tap r≤i → Ruler.frame c.x t i=Ruler.frame c.x (c.P*(n-m)+t) i := by
  have v := (repeats c 0 (n-m) r).mpr ((iffDiff c _ l).mp a)
  intro t i f
  have g := v t i f
  simpa [picture] using g

end Rule30.ForwardLoom.Bobbin.Guard
