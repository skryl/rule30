import Rule30.LampStopBorrowLive

/-!
A finite diagonal input word and its exact row of operand sites.
The seam test certifies that a local change on the operand strip
leaves every site feeding later inputs unchanged after its last tick.
-/
namespace Rule30.LampStop.Borrow.Plate
open Diagonal (Digit)
open Diagonal.Packets (readAt)

def cell (x : Row) (j : Int) (i : Nat) := x (j-1-i)

def Band (x : Row) (j : Int) (n p : Nat) := ∀i,i<2*n → cell x j i=p.testBit i

def tick (p : Nat) := (p >>> 2) ^^^ (p ||| (p >>> 1))

def word : Nat → Nat → List Digit
  | 0,_ => []
  | n+1,p => (p.testBit 1,p.testBit 0)::word n (tick p)

def quiet : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,p,q =>
    (p.testBit (2*n+1)==q.testBit (2*n+1)) &&
    ((p.testBit (2*n) || p.testBit (2*n+1))==(q.testBit (2*n) || q.testBit (2*n+1))) &&
    quiet n (tick p) (tick q)

@[simp] theorem word_length (n p : Nat) : (word n p).length=n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [word,List.length_cons,ih]

theorem advance (x : Row) (j : Int) (i : Nat) :
    cell (run x 1) (j-1) i=(cell x j (i+2) ^^ (cell x j i || cell x j (i+1))) := by
  simp only [cell,run,Rule30.step,localRule]
  rw [Bool.or_comm]
  rw [show j-1-1-↑i-1=j-1-↑(i+2:Nat) by omega,
    show j-1-1-↑i+1=j-1-↑i by omega,show j-1-1-↑i=j-1-↑(i+1:Nat) by omega]

variable {x y : Row} {j : Int} {n p q : Nat}

theorem Band.next (a : Band x j (n+1) p) : Band (run x 1) (j-1) n (tick p) := by
  intro i l
  rw [advance,a _ (by omega),a _ (by omega),a _ (by omega),
    tick,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  rw [Nat.add_comm 2 i,Nat.add_comm 1 i]

theorem Band.read (a : Band x j n p) : Reads x (j-1) 0 (word n p) := by
  induction n generalizing x j p with
  | zero => intro t h;simp at h
  | succ n ih =>
    intro t l
    rw [Nat.zero_add]
    cases t with
    | zero =>
      have h := a 1 (by omega)
      have k := a 0 (by omega)
      simp only [cell,Int.natCast_zero,Int.natCast_one,Int.sub_zero] at h k
      simp only [readAt,run,word,List.getElem_cons_zero,Int.natCast_zero,Int.sub_zero,h,k]
    | succ t =>
      have h := ih a.next t (by simp at l;simpa using l)
      rw [Nat.zero_add,show j-1-1=j-1-↑(1:Nat) by omega,later,Nat.add_comm 1] at h
      exact h

theorem band (a : Reads x (j-1) 0 (word n p)) : Band x j n p := by
  let y : Row := fun r => p.testBit (j-1-r).toNat
  have b : Band y j n p := by
    intro i _
    rw [cell];dsimp [y];rw [show (j-1-(j-1-i)).toNat=i by omega]
  intro i l
  rw [←b i l,cell,cell]
  exact same_strip a b.read _ (by rw [word_length];omega) (by omega)

private theorem outside_next (a : Band x j (n+1) p) (b : Band y j (n+1) q)
    (h : ∀i,2*(n+1)≤i → cell x j i=cell y j i)
    (u : p.testBit (2*n+1)=q.testBit (2*n+1))
    (v : (p.testBit (2*n) || p.testBit (2*n+1))=(q.testBit (2*n) || q.testBit (2*n+1))) :
    ∀i,2*n≤i → cell (run x 1) (j-1) i=cell (run y 1) (j-1) i := by
  intro i l
  rw [advance,advance,h _ (by omega)]
  by_cases f : i=2*n
  · subst i
    rw [a _ (by omega),a _ (by omega),b (2*n) (by omega),b (2*n+1) (by omega),v]
  rw [h (i+1) (by omega)]
  by_cases e : i=2*n+1
  · subst i;rw [a _ (by omega),b (2*n+1) (by omega),u]
  rw [h i (by omega)]

theorem isolate (a : Band x j n p) (b : Band y j n q)
    (h : ∀i,2*n≤i → cell x j i=cell y j i)
    (u : quiet n p q=true) :
    ∀i,cell (run x n) (j-n) i=cell (run y n) (j-n) i := by
  induction n generalizing p q x y j with
  | zero => simpa [run] using h
  | succ n ih =>
    simp only [quiet,Bool.and_eq_true,beq_iff_eq] at u
    have f := outside_next a b h u.1.1 u.1.2
    rw [show j-↑(n+1:Nat)=j-1-↑n by omega,Nat.add_comm n 1,run_add,run_add]
    exact ih a.next b.next f u.2

end Rule30.LampStop.Borrow.Plate
