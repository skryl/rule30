import Rule30.TransitTapWords

/-!
Finite sums over binary codes. A uniform admissible mask acts as a
fair coin at an open bit, with every earlier mask kept fixed.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

def push (b : Bool) (x : Tape) : Tape
  | 0 => b
  | i+1 => x i

def each : Nat → (Tape → Nat) → Nat
  | 0, h => h (fun _ => false)
  | n+1, h => each n (fun x => h (push false x)) + each n (fun x => h (push true x))

theorem each_add (n : Nat) (h k : Tape → Nat) :
    each n (fun x => h x + k x) = each n h + each n k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    simp only [each,ih]
    omega

theorem each_const (n k : Nat) : each n (fun _ => k) = 2^n*k := by
  induction n with
  | zero => simp [each]
  | succ n ih => rw [each,ih,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

theorem each_scale (n k : Nat) (h : Tape → Nat) :
    each n (fun x => k*h x) = k*each n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [each,ih,Nat.mul_add]

theorem join_push (n : Nat) (s : Bool) (a b : Tape) :
    join (n+1) (push s a) b = push s (join n a b) := by
  funext i
  cases i <;> simp [join,push]

theorem each_block (n m : Nat) (h : Tape → Nat) :
    each (n+m) h = each n (fun a => each m (fun b => h (join n a b))) := by
  induction n generalizing h with
  | zero =>
    simp only [Nat.zero_add,each]
    congr 1
  | succ n ih =>
    rw [Nat.succ_add,each,each]
    simp only [join_push,ih]

def Depends (n : Nat) (h : Tape → Nat) := ∀ a b, Agree n a b → h a = h b

theorem Depends.push {n : Nat} {h : Tape → Nat} (d : Depends (n+1) h) (s : Bool) :
    Depends n (fun x => h (Lift.push s x)) := by
  intro a b e
  apply d
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact e _ (by omega)

theorem each_translate (n : Nat) (c : Tape) (h : Tape → Nat) (d : Depends n h) :
    each n (fun x => h (fun i => c i ^^ x i)) = each n h := by
  induction n generalizing c h with
  | zero => exact d _ _ (fun _ hi => by omega)
  | succ n ih =>
    have e (b : Bool) (x : Tape) :
        (fun i => c i ^^ push b x i) = push (c 0 ^^ b) (fun i => c (i+1) ^^ x i) := by
      funext i
      cases i <;> rfl
    rw [each,each]
    simp only [e]
    rw [ih _ _ (d.push _),ih _ _ (d.push _)]
    cases c 0 <;> first | rfl | exact Nat.add_comm _ _

theorem decode_xor (n : Nat) (a b : Tape) :
    decode n (fun i => a i ^^ b i) = plus (decode n a) (decode n b) := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      have e : shift (2^(n+1)) (fun i => a i ^^ b i) =
          fun i => shift (2^(n+1)) a i ^^ shift (2^(n+1)) b i := rfl
      rw [decode,decode,decode,e,ih n (by omega)]
      funext x
      exact (show ∀ a b c d e : Bool, ((a ^^ b) ^^ (c && (d ^^ e))) =
        ((a ^^ (c && d)) ^^ (b ^^ (c && e))) by decide) _ _ _ _ _

def coin (q : Bool) (h : Bool → Nat) := h false + h q

theorem balanced {f : Transform} (u : Unitriangular f) (x : Tape) (n : Nat) (h : Bool → Nat) :
    2 * each (width n) (fun a => h (total f x n (decode n a))) =
      2^(width n) * coin (openBit (tap f x) n) h := by
  cases z : openBit (tap f x) n with
  | false =>
    simp only [forced u z (legal n _),each_const,coin,Nat.mul_add]
    omega
  | true =>
    obtain ⟨c,s,k⟩ := interchange u z
    obtain ⟨b,d⟩ := onto s
    let v (a : Tape) := h (total f x n (decode n a))
    have p : Depends (width n) v := by
      intro a b e
      unfold v
      rw [unique.mpr e]
    have e : (fun a => v a + v (fun i => b i ^^ a i)) = fun _ => coin true h := by
      funext a
      unfold v
      rw [decode_xor,d,k]
      cases total f x n (decode n a) <;> first | rfl | exact Nat.add_comm _ _
    have q := congrArg (each (width n)) e
    rw [each_add,each_translate _ b v p,each_const] at q
    rw [Nat.two_mul]
    exact q

end Rule30.Controlled.Exact.Lift
