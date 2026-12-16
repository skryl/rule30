import Rule30.CompassQueueFlareResendSource

/-! A complete trace of the receiver until its first catch.
The scan retains the entire growing upper word at each step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

/-- The receiver observes a phase and a low data bit. The other
bit is the current state of its gate. -/
def arrival (x : Row) (a : Int) := Port.phase x a ∧ x (a+10)=false

/-- Physical conditions at one attempt, including the receiver's
return to its original nine cells before that attempt. -/
def sample (x : Row) (a : Int) (j : Nat) (gate data : Bool) :=
  Port.Rest (run x (11*j)) a ∧
  run x (11*j+9) (a+9)=gate ∧ run x (11*j+9) (a+10)=data

def scan (g d : Nat → Bool) (i : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | m+1,y =>
      (y%512==120) &&
      ((Rounds.walk y 9).testBit 9==g i) &&
      ((Rounds.walk y 9).testBit 10==d i) &&
      (Rounds.cycle y%16==8) &&
      scan g d (i+1) m (Rounds.cycle y)

variable {x : Row} {a : Int} {i j y m t : Nat} {g d : Nat → Bool}

theorem checked (h : Armed x a) (v : Top x a y)
    (e : scan g d i m y=true) :
    ∀ j<m,sample x a j (g (i+j)) (d (i+j)) := by
  induction m generalizing x y i with
  | zero => intro j p;omega
  | succ m ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨⟨⟨w,l⟩,r⟩,b⟩,s⟩ := e
    intro j p
    cases j with
    | zero =>
      have u := Rounds.path h v (show 9≤11 by decide)
      exact ⟨⟨h.1,(Rounds.packed v _).trans w⟩,(u 9).trans l,(u 10).trans r⟩
    | succ j =>
      have u := h.rearmed ((Rounds.reading h v).trans b)
      have f := ih u (Rounds.path h v (by decide)) s j (by omega)
      rw [show i+1+j=i+(j+1) by omega] at f
      rw [sample,Nat.mul_succ,Nat.add_comm,run_add,Nat.add_assoc,run_add]
      exact f

theorem arrived (h : Port.Rest x a) (f : Port.firstDouble x a j)
    (l : t≤11*j+9) :
    arrival (run x t) a ↔ t%11=9 ∧ run x (11*(t/11)+9) (a+10)=false := by
  rw [arrival,h.phase (fun i hi => f.2 _ (by omega))]
  by_cases e : t%11=9
  · rw [show 11*(t/11)+9=t by omega]
  exact ⟨fun p => False.elim (e p.1),fun p => False.elim (e p.1)⟩

theorem pulse (h : Port.Rest x a) (f : Port.firstDouble x a j)
    (l : t≤11*j+9) : Port.pulse (run x t) a ↔ t=11*j+9 := by
  have p := h.start f
  constructor
  · intro u
    exact Nat.le_antisymm l (Nat.le_of_not_lt (fun v => p.2 _ v u))
  rintro rfl
  exact p.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
