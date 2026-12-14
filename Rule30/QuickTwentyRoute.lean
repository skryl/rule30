import Rule30.QuickTwentySteer

/-!
Connect the arbitrary-distance two-input transmitter to the recurring
controller. The only change on the right from Jump is to leave twelve
more sites of the original tile in place before the arbitrary suffix.
-/
namespace Rule30.Quick.Seven.Repeater
open Jump (Form time source sample)
open Decade (packed rewind)
open Twenty (Runs)

def extra (n u : Nat) :=
  sample (fun i => base 0 (i+↑(time n)+25)) 12 ||| (u <<< 12)
def frame (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  Jump.word n (Jump.select g) a b (extra n u)
def socket (s : Bool) := rewind (Twenty.ground 0) (control s) 0 18
def left (n : Nat) (s : Bool) := rewind (socket s) Jump.schedule 0 (time n)
def initial (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  packed (left n (Jump.positive g)) (frame n g a b u)
def landed (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  Decade.word (frame n g a b u) Jump.schedule (time n)
def entry (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  select (Jump.positive g) (landed n g a b u)
def date (n : Nat) := time n+18

private theorem untouched (n : Nat) (f : Form) (a b : Bool) (i : Nat) (l : time n+25≤i) :
    source n f a b (1+↑i)=base 0 (1+↑i) := by
  have p : Jump.mask f a b<2^23 :=
    (show ∀ d : Form, ∀ a b : Bool, Jump.mask d a b<2^23 by decide +kernel) f a b
  rw [source,launch,Seven.signal,if_neg (by unfold offset;unfold time at l;omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide)
      (by unfold time at l;unfold offset;omega))),Bool.xor_false]

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem agree : Jump.Fits (source n (Jump.select g) a b) (frame n g a b u) (time n+37) := by
  intro i l
  rw [frame,Jump.word_bit]
  split
  · rfl
  next h =>
    have r : i-(time n+25)<12 := by omega
    rw [untouched _ _ _ _ _ (by omega),extra,Nat.testBit_or,Jump.sample_bit,
      Nat.testBit_shiftLeft,decide_eq_true r,decide_eq_false (by omega : ¬12≤i-(time n+25))]
    simp only [Bool.true_and,Bool.false_and,Bool.or_false]
    congr 1
    omega

theorem after (j : Nat) : initial n g a b u (↑(time n)+38+↑j)=u.testBit j := by
  rw [initial,frame,show (↑(time n):Int)+38+↑j=1+↑(time n+37+j) by omega,
    Decade.east,Jump.word_bit,if_neg (by omega),show time n+37+j-(time n+25)=12+j by omega]
  simp [extra,Nat.testBit_or,Jump.sample_bit,Nat.testBit_shiftLeft,show ¬12+j<12 by omega,show 12+j-12=j by omega]

theorem raw (i : Int) :
    initial n g a b u i=if i=Jump.first n then a else if i=Jump.second n then b
      else initial n g false false u i := by
  by_cases h : i≤0
  · unfold initial packed
    rw [if_pos h,if_pos h,if_neg (by unfold Jump.first;omega),if_neg (by unfold Jump.second;omega)]
  have e := Jump.raw n g a b (extra n u) i
  unfold initial frame
  unfold Jump.initial at e
  simp only [packed,if_neg h] at e ⊢
  exact e

private theorem arrived (j : Nat) (l : j≤time n) :
    Jump.Fits (run (source n (Jump.select g) a b) j)
      (Decade.word (frame n g a b u) Jump.schedule j) (time n+37-j) := by
  induction j with
  | zero => exact agree _ _ _ _ _
  | succ j ih =>
    have v := ih (by omega)
    rw [show time n+37-j=time n+37-(j+1)+1 by omega] at v
    have r := v.step
    rw [(Jump.prepared _ _ _ _).track j (by omega) 0 (by decide)] at r
    exact r

theorem accepted : Decade.Accepts (frame n g a b u) Jump.schedule (time n) :=
  (Jump.prepared _ _ _ _).accepts (Jump.source_word n (Jump.select g) a b (extra n u))

theorem receiver : Decade.Accepts (landed n g a b u) (control (Jump.positive g)) 18 ∧
    Twenty.Bridge (entry n g a b u) (Program.value g a b) := by
  obtain ⟨i,h⟩ := signal n (Jump.select g) a b
  have y : Agree (landed n g a b u) (payload (Jump.pulse (Jump.select g) a b) i) 37 :=
    fun j l => ((arrived n g a b u _ (by omega)) j (by omega)).symm.trans (h j l)
  have v := steer y (Jump.positive g)
  rw [Jump.valid] at v
  exact v

theorem land : run (initial n g a b u) (time n)=packed (socket (Jump.positive g)) (landed n g a b u) :=
  (accepted n g a b u).final _

theorem operating : run (initial n g a b u) (date n)=Twenty.row (entry n g a b u) := by
  rw [date,run_add,land]
  exact (receiver n g a b u).1.final _

theorem live : Runs (run (initial n g a b u) (date n)) :=
  ⟨_,(receiver n g a b u).2.1,operating _ _ _ _ _⟩

theorem answers :
    Twenty.answer (run (initial n g a b u) (date n))=Program.value g a b ∧
    Twenty.answer (run (initial n g a b u) (date n+20))=(!Program.value g a b) := by
  have h := (receiver n g a b u).2
  rw [run_add,operating,Twenty.read h.1,Twenty.pass h.1.1,Twenty.read (Twenty.reset h.1.1)]
  exact ⟨h.2.1,Twenty.next_result h⟩

end Rule30.Quick.Seven.Repeater
