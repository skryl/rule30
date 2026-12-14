import Rule30.TwiceUse

/-!
The one-bit changes can be composed at their actual write dates.
All unchanged digits use their ordinary values. At each step the
true row agrees everywhere with an unedited orbit.
-/
namespace Rule30.Twice
open Diamond (Digits borrow)
open Diagonal.Packets.Ground (right)
open Forward (put)

def combine (p q : Digits) (n : Nat) : Digits :=
  fun i => if i<n then q i else p i

private theorem append (p q : Digits) (n : Nat) :
    alter (combine p q n) n (q n)=combine p q (n+1) := by
  funext i
  by_cases eq : i=n
  · subst i
    rw [alter,if_pos rfl,combine,if_pos (by omega)]
  rw [alter,if_neg eq,combine,combine]
  by_cases lt : i<n
  · rw [if_pos lt,if_pos (by omega)]
  rw [if_neg lt,if_neg (by omega)]

def batch (p q : Digits) : Nat → Row
  | 0 => run (seed true p) 204
  | i+1 => run (put (batch p q i) (cell i) (q i)) 264

theorem exact_batch (p q : Digits) (i : Nat) :
    batch p q i=run (seed true (combine p q i)) (atFirst i) := by
  induction i with
  | zero =>
    rw [batch,show combine p q 0=p by funext j;simp [combine]]
    rfl
  | succ i ih =>
    rw [batch,ih,continue_from,append,
      show atFirst i+264=atFirst (i+1) by unfold atFirst clock;omega]

theorem current (p q : Digits) (i : Nat) : batch p q i (cell i)=p i := by
  rw [exact_batch]
  have z := (high true (combine p q i) i).first
  change right (seed true (combine p q i)) (clock i+204) (addr i)=p i
  rw [z,show combine p q i i=p i by simp [combine],early];simp

theorem downstream (p q : Digits) (i : Nat) :
    let r := put (batch p q i) (cell i) (q i)
    let c := borrow q true i
    right r 12 (cell i)=(q i ^^ c) ∧
    right r 263 (addr (i+1)+10+↑(atFirst i))=(c && !q i) ∧
    right r 276 (addr (i+1)+↑(atFirst i))=(p (i+1) ^^ (c && !q i)) := by
  have b (k : Nat) (h : k≤i) : borrow (combine p q i) true k=borrow q true k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [carry_step,carry_step,ih (by omega),combine,if_pos (by omega)]
  have z := uses (combine p q i) i (q i)
  simp only [trial,b i (Nat.le_refl _),
    show combine p q i (i+1)=p (i+1) by rw [combine,if_neg (by omega)]] at z
  rw [exact_batch]
  exact z

def zeros : Digits := fun _ => false

private theorem constant (i : Nat) : borrow zeros true i=true := by
  induction i with
  | zero => rfl
  | succ i ih => rw [carry_step,ih];rfl

theorem unbounded (k i : Nat) (h : k<i) (v : Bool) :
    let r := trial zeros k v
    let t := clock i-atFirst k
    let j := addr i+↑(atFirst k)
    right r (t+204) j=false ∧ right r (t+216) j=(!v) := by
  let q := alter zeros k v
  have b (n : Nat) (hn : k<n) : borrow q true n=(!v) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : n=k
      · rw [eq,carry_step,show borrow q true k=borrow zeros true k from borrow_at _ _ _,
          constant,show q k=v by simp [q,alter],carry,Bool.true_and]
      rw [carry_step,ih (by omega),show q n=false by simp [q,alter,eq,zeros],carry]
      simp
  have a := (high true q i).first
  have z := (high true q i).second
  have f : q i=false := by simp [q,alter,zeros,show i≠k by omega]
  rw [f,early] at a
  rw [combined,f,b i h] at z
  simp only [Bool.not_true,Bool.false_and,Bool.false_xor] at a z
  have le : atFirst k≤clock i := by unfold atFirst clock;omega
  dsimp only [trial,right]
  rw [continue_from,continue_from,
    show atFirst k+(clock i-atFirst k+204)=clock i+204 by omega,
    show atFirst k+(clock i-atFirst k+216)=clock i+216 by omega,
    show addr i+↑(atFirst k)+↑(clock i-atFirst k+204:Nat)=addr i+↑(clock i+204:Nat)
      by omega,
    show addr i+↑(atFirst k)+↑(clock i-atFirst k+216:Nat)=addr i+↑(clock i+216:Nat)
      by omega]
  exact ⟨a,z⟩

end Rule30.Twice
