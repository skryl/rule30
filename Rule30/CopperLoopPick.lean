import Rule30.CopperLoopSignal

/-! Choose one of 41 placements of a quiet reference. A run of 41
zeros on a single moving ray instead certifies 81 consecutive zeros
on one row, which makes the alternative sender available. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

theorem cone {x : Row} {j : Int} {t : Nat} (m : Nat)
    (h : ∀d≤m,frame x (t+d) j=false) :
    ∀i,j≤i → i≤j+2*↑m → frame x t i=false := by
  induction m generalizing j with
  | zero =>
    intro i lo hi
    rw [show i=j by omega];exact h 0 (by decide)
  | succ m ih =>
    have next (d : Nat) (e : d≤m) :
        frame x (t+d) (j+1)=false ∧ frame x (t+d) (j+2)=false := by
      have w : localRule (frame x (t+d) j) (frame x (t+d) (j+1))
          (frame x (t+d) (j+2))=false := by
        have g := h (d+1) (by omega)
        rw [←Nat.add_assoc,frame,run,step] at g
        unfold frame
        apply Eq.trans _ g
        congr 2 <;> omega
      simp [localRule,h d (by omega)] at w
      exact w
    intro i lo hi
    by_cases l : i=j
    · rw [l];exact h 0 (Nat.zero_le _)
    by_cases a : i=j+1
    · rw [a];exact (next 0 (Nat.zero_le _)).1
    exact ih (j:=j+2) (fun d e => (next d e).2) i (by omega) (by omega)

def probe (k d : Nat) := frame anchor (delay k-1+d) (ref.tap (rank k)+1)
def choice (k : Nat) := Odometer.first (probe k) 40
def direct (k : Nat) := probe k (choice k)
def shift (k : Nat) := if direct k then choice k else 0
def tail (k : Nat) (i : Int) :=
  run anchor (delay k-1+shift k) (i+↑(shift k))

variable (k : Nat)

theorem limit : shift k≤40 := by
  unfold shift choice
  split
  · exact (Odometer.first_spec ..).1
  decide

theorem stripped (a : direct k=false) (i : Int) (l : 31≤i) (r : i≤111) :
    tail k i=false := by
  have u := Odometer.first_spec (probe k) 40
  have allOff (d : Nat) (g : d≤40) : probe k d=false := by
    by_cases f : d<choice k
    · exact u.2.1 _ f
    rw [show d=choice k by have v : choice k=40 := u.2.2 a;omega]
    exact a
  rw [tail,shift,a,if_neg (by decide),Nat.add_zero,Int.natCast_zero,Int.add_zero]
  have e := cone (x:=anchor) (t:=delay k-1) (j:=ref.tap (rank k)+1)
    40 allOff (i-↑(delay k-1:Nat))
  rw [frame,Int.sub_add_cancel] at e
  rw [offset,delay] at e
  exact e (by omega) (by omega)

theorem selected : tail k 31=direct k := by
  cases a : direct k with
  | false => exact stripped k a _ (by decide) (by decide)
  | true =>
    rw [tail,shift,a,if_pos rfl]
    unfold direct probe at a
    rw [frame,offset,delay,show (0:Int)-↑(distance k)+1+
      ↑(31+distance k-1+choice k:Nat)=31+↑(choice k) by omega] at a
    exact a

theorem anchorLower (t : Nat) : Lower (run anchor t) 0 (1+t) := by
  induction t with
  | zero => exact Queue.Tower.Sentry.Canal.lower 0 1 0
  | succ t ih => exact ih.next (calm 0 _)

end Rule30.Copper.Loop
