import Rule30.RecurrentSwitch

/-!
A finite sequence of physical instructions. G selects its own
successor from a programmed pair. After the last instruction the
ordinary background keeps the final output in circulation indefinitely.
Program preparation depends on the instructions alone. The two initial
input sites are varied independently of that preparation.
-/
namespace Rule30.Recurrent.Line
open Rule30.Packet Routing Routing.Op

abbrev Schedule := Nat → Nat

def duration (d : Schedule) (n : Nat) := 40+8*d n

def count (d : Schedule) : Nat → Nat
  | 0 => 0
  | n+1 => count d n + duration d n

def compile (d : Schedule) : Nat → List Instruction → Row
  | _, [] => ground
  | n, q::qs => control q (clock (8*d n) (compile d (n+1) qs))

def stream : List Instruction → Nat → List Instruction
  | qs, 0 => qs
  | qs, n+1 => (stream qs n).tail

def head (qs : List Instruction) : Instruction := qs.headD (false,true)
def letter (qs : List Instruction) (n : Nat) := head (stream qs n)

def result (a b : Bool) (qs : List Instruction) : Nat → Bool
  | 0 => !(a && b)
  | n+1 => choose (letter qs n) (result a b qs n)

def input (d : Schedule) (qs : List Instruction) (a b : Bool) : Row := fun i =>
  if i < 0 then clock 32 (compile d 0 qs) i else source a b i

def start (d : Schedule) (qs : List Instruction) (a b : Bool) :=
  frame (input d qs a b) 32

theorem compiler_tail (d : Schedule) (n : Nat) (qs : List Instruction) :
    ∃ k, Tail (compile d n qs) k := by
  induction qs generalizing n with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨k,h⟩ := ih (n+1)
    exact ⟨_,control_tail (clock_tail h (8*d n)) q⟩

theorem fixed_left (d : Schedule) (qs : List Instruction) :
    ∃ k : Nat, ∀ a b i, i < -12238*(k:Int) → input d qs a b i = ground i := by
  obtain ⟨k,h⟩ := compiler_tail d 0 qs
  refine ⟨k+32,?_⟩
  intro a b i hi
  rw [input,if_pos (by omega)]
  exact clock_tail h 32 i hi

theorem fixed_right (d : Schedule) (qs : List Instruction) (a b : Bool)
    (i : Int) (hi : 256 ≤ i) : input d qs a b i = false := by
  rw [input,if_neg (by omega)]
  exact seed_right _ _ _ hi

theorem raw (d : Schedule) (qs : List Instruction) (a b : Bool) :
    input d qs a b 21 = a ∧ input d qs a b 32 = b := by
  simp only [input,if_neg (show ¬(21:Int)<0 by decide),if_neg (show ¬(32:Int)<0 by decide)]
  exact sites _ _

theorem apart (d : Schedule) (qs : List Instruction) (a b : Bool) (i : Int)
    (u : i ≠ 21) (v : i ≠ 32) : input d qs a b i = input d qs false false i := by
  simp only [input,other a b i u v]

theorem prepare (d : Schedule) (qs : List Instruction) (a b : Bool) :
    At (start d qs a b) (compile d 0 qs) (signal (!(a && b))) := by
  have l : LeftEq (input d qs a b) (clock 32 (compile d 0 qs)) :=
    fun i hi => if_pos hi
  have p : Has (input d qs a b) 0 256 (initial a b) := by
    intro i hi
    rw [input,if_neg (by omega)]
    exact seed_word _ _ _ hi
  rw [signal,Bool.not_not]
  exact load_segment l p (by decide) (nand_ok a b)

theorem fixed_clock (k : Nat) : LeftEq ground (clock k ground) := by
  intro i hi
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have p := ready safe (clock k ground)
    apply recover safe present p.1 (n:=(-i).toNat) _ i (by omega) hi
    intro j _ hj
    rw [cycle j hj,p.2 j hj]
    exact ih j hj

theorem clock_add (k n : Nat) (y : Row) : clock (k+n) y = clock k (clock n y) := by
  induction k with
  | zero => rw [Nat.zero_add,clock]
  | succ k ih => rw [Nat.succ_add,clock,clock,ih]

theorem peel (d : Schedule) (n : Nat) (qs : List Instruction) :
    LeftEq (compile d n qs) (control (head qs) (clock (8*d n) (compile d (n+1) qs.tail))) := by
  cases qs with
  | cons q qs => exact fun _ _ => rfl
  | nil =>
    change LeftEq ground (clock 40 (clock (8*d n) ground))
    rw [← clock_add]
    exact fixed_clock _

theorem skip {x y : Row} {k : Nat} {g : Bool}
    (r : At x (clock (8*k) y) (signal g)) : At (frame x (8*k)) y (signal g) := by
  have e : advance (signal g) (8*k) = signal g := by
    apply Fin.ext
    unfold advance
    simp only
    omega
  have p := r.skip
  rwa [e] at p

def stage (d : Schedule) (qs : List Instruction) (a b : Bool) (n : Nat) :=
  frame (start d qs a b) (count d n)

theorem running (d : Schedule) (qs : List Instruction) (a b : Bool) (n : Nat) :
    At (stage d qs a b n) (compile d n (stream qs n)) (signal (result a b qs n)) := by
  induction n with
  | zero =>
    rw [stage,count,frame_zero,stream,result]
    exact prepare _ _ _ _
  | succ n ih =>
    have r : Setup (stage d qs a b n) (clock (8*d n) (compile d (n+1) (stream qs n).tail))
        (letter qs n) (result a b qs n) :=
      ⟨ih.base.trans (peel _ _ _),ih.data⟩
    have h := skip r.next
    rw [stage,count,frame_add,duration,frame_add,stream,result]
    exact h

theorem issue (d : Schedule) (qs : List Instruction) (a b : Bool) (n : Nat) :
    Setup (stage d qs a b n) (clock (8*d n) (compile d (n+1) (stream qs n).tail))
      (letter qs n) (result a b qs n) :=
  let r := running d qs a b n
  ⟨r.base.trans (peel _ _ _),r.data⟩

theorem output (d : Schedule) (qs : List Instruction) (a b : Bool) (n : Nat) :
    gate (stage d qs a b n) 0 = result a b qs n :=
  (running d qs a b n).output.2

end Rule30.Recurrent.Line
