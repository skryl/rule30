import Rule30.QuickJumpSource
import Rule30.QuickDecadeLogic

/-!
Begin with a finite word in place of the right half of the periodic
channel. The receiver depends on the distance and the terminal rail.
It can be installed without inspecting the transmitted data.
-/
namespace Rule30.Quick.Seven.Jump
open Decade (Rail Schedule packed Accepts)

def Fits (x : Row) (y n : Nat) :=
  ∀ i : Nat, i<n → x (1+↑i)=y.testBit i

variable {x : Row} {n d t y : Nat} {p : Bool}

theorem Fits.step (h : Fits x y (n+1)) :
    Fits (Rule30.step x) (Watched.tick (x 0) y) n := by
  intro i hi
  cases i with
  | zero =>
    rw [Rule30.step,show (1:Int)+↑(0:Nat)-1=0 by decide,show (1:Int)+↑(0:Nat)+1=1+↑(1:Nat) by decide,
      h 0 (by omega),h 1 (by omega),Watched.tick_zero]
  | succ i =>
    rw [Rule30.step,show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,
      show (1:Int)+↑(i+1:Nat)+1=1+↑(i+2:Nat) by omega,h _ (by omega),
      h _ (by omega),h _ (by omega),Watched.tick_next]

theorem Fits.clear (h : Fits x y n) (l : 8≤n) (a : Clear x) (r : Rail) :
    Clear (packed r y) := by
  intro b q
  apply a b
  intro i
  rw [h _ (by omega),←Decade.east r]
  exact q i

theorem Window.track (h : Window x d p) (j : Nat) (u : j≤d) (i : Int) (l : i≤0) :
    run x j i=base j i := by
  induction j generalizing i with
  | zero => exact h.left _ l
  | succ j ih =>
    have a := h.quiet j u
    have b := Seven.quiet j
    rw [run,←evolve,step,step,ih (by omega) _ (by omega),ih (by omega) _ l]
    by_cases m : i=0
    · subst i
      rw [Watched.alarm_iff,ih (by omega) 0 (by omega)] at a
      rw [Watched.alarm_iff] at b
      cases e : base j 0
      · have s := Bool.eq_false_iff.mpr (fun f => a ⟨e,f⟩)
        have t := Bool.eq_false_iff.mpr (fun f => b ⟨e,f⟩)
        rw [show (0:Int)+1=1 by decide,s,t]
      simp [localRule]
    rw [ih (by omega) _ (by omega)]

def schedule : Schedule := fun j => (base j 0,false)

theorem Window.frame (h : Window x d p) (v : Fits x y (d+25)) (j : Nat) (l : j≤d) :
    Fits (run x j) (Decade.word y schedule j) (d+25-j) := by
  induction j with
  | zero => exact v
  | succ j ih =>
    have a := ih (by omega)
    rw [show d+25-j=d+25-(j+1)+1 by omega] at a
    have b := a.step
    rw [h.track j (by omega) 0 (by decide)] at b
    exact b

theorem Window.accepts (h : Window x d p) (v : Fits x y (d+25)) : Accepts y schedule d := by
  intro j l
  have a := h.quiet j l
  have b := h.frame v j (by omega) 0 (by omega)
  rw [Int.natCast_zero,Int.add_zero] at b
  rw [Watched.alarm_iff,h.track j (by omega) 0 (by decide),b] at a
  unfold Decade.Matches schedule
  cases e : base j 0
  · have q := Bool.eq_false_iff.mpr (fun f => a ⟨e,f⟩)
    exact q
  rfl

theorem Window.payload_word (h : Window x d p) (v : Fits x y (d+25)) :
    Agree (Decade.word y schedule d) (front p) 25 :=
  fun i hi => (h.frame v d (by omega) i (by omega)).symm.trans (h.payload i hi)

theorem Window.quiet_until (h : Window x d p) (v : Fits x y (d+25)) (r : Rail)
    (j : Nat) (l : j<d) : Clear (run (Decade.start r schedule d y) j) := by
  rw [(h.accepts v).run _ _ (by omega)]
  exact (h.frame v j (by omega)).clear (by omega) (h.clear j l) _

def sample (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 => sample x i ||| ((x (1+↑i)).toNat <<< i)

private theorem bit (v : Bool) (i j : Nat) :
    (v.toNat <<< i).testBit j=(decide (j=i) && v) := by
  cases v
  · simp
  rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

theorem sample_bit (x : Row) (i j : Nat) :
    (sample x i).testBit j=(decide (j<i) && x (1+↑j)) := by
  induction i with
  | zero => simp [sample]
  | succ k ih =>
    rw [sample,Nat.testBit_or,bit,ih]
    by_cases a : j=k
    · subst j;simp
    rw [decide_eq_false a,Bool.false_and,Bool.or_false,
      show (decide (j<k+1))=decide (j<k) by simp;omega]

def word (n : Nat) (f : Form) (a b : Bool) (u : Nat) :=
  let s := time n+25
  sample (source n f a b) s ||| (u <<< s)

theorem word_bit (n : Nat) (f : Form) (a b : Bool) (u i : Nat) :
    (word n f a b u).testBit i=
      if i<time n+25 then source n f a b (1+↑i) else u.testBit (i-(time n+25)) := by
  simp only [word,Nat.testBit_or,sample_bit,Nat.testBit_shiftLeft]
  split
  · next h => simp [h,show ¬time n+25≤i by omega]
  next h => simp [h,show time n+25≤i by omega]

theorem source_word (n : Nat) (f : Form) (a b : Bool) (u : Nat) :
    Fits (source n f a b) (word n f a b u) (time n+25) :=
  fun i h => by rw [word_bit,if_pos h]

end Rule30.Quick.Seven.Jump
