import Rule30.BobbinParityRead

/-! A fixed-period update has full degree. At least one of its constituent one-tick OR tests also has full degree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

theorem agree {f g : Nat → Bool} (h : ∀ i<n,f i=g i) : parity f n=parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,h n (by omega),ih (fun i l => h _ (by omega))]

theorem telescope (f : Nat → Bool) (n : Nat) :
    parity (fun i => f i ^^ f (i+1)) n=(f 0 ^^ f n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,ih]
    simp [Bool.xor_assoc]

variable (c : Clock)

theorem enumerate (q k : Nat) (f : Word → Bool) :
    parity (fun i => f (word c q i k)) (2^k)=mixed k f := by
  induction k generalizing f with
  | zero => simp [parity,word,mixed]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,RawCounter.parity_add,RawCounter.parity_pair,mixed,←ih]
    apply agree
    intro i _
    rw [Nat.add_comm (2^k),snoc,snoc,stable,toggle]
    cases digit c q i k <;> simp [Bool.xor_comm]

theorem localParity (q k : Nat) :
    mixed k (gate c q k)=parity (fun m => control c q m k) (2^k) := by
  rw [←enumerate c q]
  exact agree (fun _ h => (read c q k h).1)

theorem full (q k : Nat) : mixed k (update c q k)=true := by
  rw [←enumerate c q,agree (g:=fun m => change c q m k) (fun _ h => (read c q k h).2)]
  have h := telescope (fun i => digit c q i k) (2^k)
  have t := toggle c q 0 k
  rw [Nat.zero_add] at t
  rw [show parity (fun m => change c q m k) (2^k)=_ from h,t]
  simp

def fold (q k : Nat) := parity (fun m => digit c q m k) (2^k)

theorem next (q k : Nat) :
    fold c (q+1) k=(fold c q k ^^ mixed k (gate c q k)) := by
  rw [fold,fold,localParity,RawCounter.parity_pair]
  exact agree (fun i _ => step c q i k)

theorem whole (q k : Nat) : fold c (q+c.P) k=(!fold c q k) := by
  have h := (full c q k).symm
  rw [←enumerate c q,agree (g:=fun m => change c q m k) (fun _ h => (read c q k h).2)] at h
  have z : (fold c q k ^^ fold c (q+c.P) k)=true := by
    rw [fold,fold,RawCounter.parity_pair,h]
    apply agree
    intro m _
    rw [change,digit,digit,digit,state,state,state,
      show date c (q+c.P) m=date c q (m+1) by unfold date;rw [Nat.mul_succ];omega]
  exact (show ∀ a b : Bool,(a ^^ b)=true → b=(!a) by decide) _ _ z

theorem single (q k : Nat) : ∃ u,u<c.P ∧ mixed k (gate c (q+u) k)=true := by
  apply Classical.byContradiction
  intro e
  have f (i : Nat) (l : i≤c.P) : fold c (q+i) k=fold c q k := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have r : mixed k (gate c (q+i) k)=false :=
        Bool.eq_false_iff.mpr (fun a => e ⟨i,by omega,a⟩)
      rw [←Nat.add_assoc,next,r,Bool.xor_false,ih (by omega)]
  have g := f _ (Nat.le_refl _)
  rw [whole] at g
  simp at g

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
