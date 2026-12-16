import Rule30.CompassQueueFlareResendTrainVeto

/-! Check all packet starts, including the ticks between visits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

def visit (p : Nat → Bool) (s y : Nat) : Nat → Bool
  | 0 => true
  | k+1 => ((((Rounds.walk y k >>> 8)%64)==47)==p (s+k)) && visit p s y k

def trace (p : Nat → Bool) (s : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | m+1,y => visit p s y 11 && (Rounds.cycle y%16==8) &&
    trace p (s+11) m (Rounds.cycle y)

variable {p : Nat → Bool} {s y m : Nat}

theorem point (h : Armed x a) (g : Top x a y) (e : visit p s y k=true)
    (l : i<k) (b : k≤11) : packet (run x i) a ↔ p (s+i)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [visit,Bool.and_eq_true,beq_iff_eq] at e
    rcases Nat.eq_or_lt_of_le (show i≤k by omega) with rfl|u
    · have f := Rounds.path h g (show i≤11 by omega)
      rw [packet,show a+8=a+↑(8:Nat) from rfl,Rounds.packed (f.higher 8),←e.1,
        beq_iff_eq]
    exact ih e.2 u (by omega)

theorem complete (h : Armed x a) (g : Top x a y) (e : trace p s m y=true) :
    ∀ i<11*m,packet (run x i) a ↔ p (s+i)=true := by
  induction m generalizing x s y with
  | zero => intro i l;omega
  | succ m ih =>
    rw [trace,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at e
    intro i l
    by_cases b : i<11
    · exact point h g e.1.1 b (by decide)
    have u := h.rearmed ((Rounds.reading h g).trans e.1.2)
    have d := ih u (Rounds.path h g (by decide)) e.2 (i-11) (by omega)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt b),show s+11+(i-11)=s+i by omega] at d
    exact d

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
