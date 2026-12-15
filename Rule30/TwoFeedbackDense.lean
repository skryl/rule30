import Rule30.TwoFeedbackControlInput

/-!
A sequence of different shielded 19-bit commands can be packed
without any intervening clock turns. Each step keeps a certified
width and a single terminal clock segment locks the resulting
packet back to its ordinary phase.
-/
namespace Rule30.Two.Feedback.Control.Dense
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op Stride

abbrev Steps := List (Nat × String)

def cmd (q : Nat) : Op := ⟨13,19,q,10⟩

def safe (q : Nat) := decide (∀ a : Fin 2, ∀ b : Fin 128, (cmd q).guard a.val b.val=true)

theorem shielded {q : Nat} (a : safe q=true) : (cmd q).Safe := by
  unfold safe at a
  exact ⟨by exact Nat.le_of_lt (by change 10<13;decide),by change 19≤20;decide,of_decide_eq_true a⟩

def load : List Nat → Row → Row
  | [],y => y
  | q::qs,y => (cmd q).load (load qs y)

def check (s : Phase) (k : Nat) (last : String) : List Nat → Steps → Nat → Nat → Bool
  | [],[],n,a => prepared k n a s (Stride.parse last)
  | q::qs,(m,p)::ps,n,a =>
    let z := join 1 19 q a
    let u := evolve z 13
    let d := Stride.parse p
    (elapsed d == 13) && checkSteps u m (19+n) z d && check s k last qs ps m u
  | _,_,_,_ => false

theorem run_all {s : Phase} {k : Nat} {last : String} {qs : List Nat} {ps : Steps}
    {x y : Row} {n a : Nat} (u : qs.all safe=true) (room : 19*k≤12574)
    (h : LeftEq x (load qs (Line.clock k y))) (v : Has x 0 n a)
    (ok : check s k last qs ps n a=true) : At (frame x (qs.length+k)) y s := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,Nat.zero_add]
      exact load_segment h v room ok
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (shielded u.1) h
      have z : Has x (-19) 19 q := f
      have t := sound (z.append v) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (load qs (Line.clock k y)) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,frame]
        congr 1
        omega
      rw [List.length_cons,show qs.length+1+k=1+(qs.length+k) by omega,frame_add]
      exact ih u.2 e j ok.2

end Rule30.Two.Feedback.Control.Dense
