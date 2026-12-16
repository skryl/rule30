import Rule30.FlarePinMovie

/-! The isolated word 110b over blanks travels west at speed one
and inverts its trailing bit on every tick. A common western
receiver leaves that moving signal intact until arrival. -/
namespace Rule30.Penta.Heddle
open Rotor.Front.Pair.Compass.Queue.Flare
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def span (n : Nat) := 24*n
def launch (n : Nat) := Pin.place (span n)+↑(span n)
def position (n t : Nat) := launch n-↑t
def seed : Row := fun i => decide (i= -3 ∨ i= -2)
def base (n : Nat) := Pin.connect seed (span n) (-↑(span n))
def row (b : Bool) (n : Nat) : Row := fun i => if i=launch n then b else base n i
def ray (b : Bool) (n t : Nat) := run (row b n) t (position n t)

theorem single (b c : Bool) (n : Nat) (i : Int) (h : i≠launch n) :
    row b n i=row c n i := by rw [row,row,if_neg h,if_neg h]

theorem moving (t : Nat) (j : Int) (h : j<0) : run seed t (j-↑t)=seed j := by
  induction t generalizing j with
  | zero => simp [run]
  | succ t ih =>
    rw [run,Rule30.step,
      show j-↑(t+1:Nat)-1=j-2-↑t by omega,
      show j-↑(t+1:Nat)+1=j-↑t by omega,
      show j-↑(t+1:Nat)=j-1-↑t by omega,
      ih (j-2) (by omega),ih (j-1) (by omega),ih j h]
    by_cases a : j< -3
    · simp only [seed,localRule,decide_eq_false (by omega : ¬(j= -3 ∨ j= -2)),
        decide_eq_false (by omega : ¬(j-1= -3 ∨ j-1= -2)),
        decide_eq_false (by omega : ¬(j-2= -3 ∨ j-2= -2))]
      rfl
    rcases (show j= -3 ∨ j= -2 ∨ j= -1 by omega) with rfl|rfl|rfl <;> decide

theorem upper (n t : Nat) (j : Int) (h : ↑t-2*(span n:Int)≤j) :
    run (base n) t (j+launch n)=run seed t j := by
  rw [base,show launch n=Pin.shift (span n) (-↑(span n)) by unfold launch Pin.shift;omega]
  exact Pin.original _ _ _ _ _ (by omega)

theorem exposed (n : Nat) (i : Int) (h : launch n-2*(span n:Int)≤i) :
    base n i=seed (i-launch n) := by
  have a := upper n 0 (i-launch n) (by omega)
  rw [Int.sub_add_cancel,run,run] at a
  exact a

theorem untouched (b : Bool) (n t : Nat) (i : Int) (l : i<position n t) :
    run (row b n) t i=run (base n) t i := by
  apply light_cone
  intro j _ h
  rw [row,if_neg (by unfold position at l;omega)]

theorem left (b : Bool) (n t : Nat) (l : t<span n) (j : Int) (h : -2≤j ∧ j<0) :
    run (row b n) t (position n t+j)=seed j := by
  rw [untouched _ _ _ _ (by omega),
    show position n t+j=j-↑t+launch n by unfold position;omega,
    upper _ _ _ (by omega),moving _ _ h.2]

theorem center (b : Bool) (n t : Nat) (l : t<span n) :
    run (row b n) t (position n t-1)=false := by
  rw [Int.sub_eq_add_neg,left b n t l _ (by omega)];rfl

theorem physical (b : Bool) (n t : Nat) (l : t≤span n) :
    ray b n t=(b ^^ decide (t%2=1)) := by
  induction t with
  | zero => simp [ray,row,position,run]
  | succ t ih =>
    have h := ih (by omega)
    rw [ray,run,Rule30.step,
      show position n (t+1)-1=position n t+(-2) by unfold position;omega,
      show position n (t+1)+1=position n t by unfold position;omega,
      show position n (t+1)=position n t-1 by unfold position;omega,
      left b n t l _ (by omega),center b n t l,←ray,h,localRule,show seed (-2)=true by decide]
    by_cases g : t%2=1
    · rw [decide_eq_true g,decide_eq_false (by omega : (t+1)%2≠1)]
      cases b <;> rfl
    rw [decide_eq_false g,decide_eq_true (by omega : (t+1)%2=1)]
    cases b <;> rfl

end Rule30.Penta.Heddle
