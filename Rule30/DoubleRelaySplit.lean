import Rule30.DoubleRelayBalanceResult

/-!
Two natural countdowns on separate halves of a row. A literal one
is the entire X head. Every cell farther east is free. The west half
contains the independent Y bank and its controller. Both heads move
one physical cell toward the station per tick.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
open Ruler Balance

def line (r : Nat) : Int := 20+512*(r:Int)
def bank (y : Nat) : Row := Contact.place (Balance.load y) y
def seed (r y : Nat) : Row := fun j =>
  if j<20 then bank y j else decide (j=line r)

structure Ready (x : Row) (r y : Nat) : Prop where
  west : Contact.Before x (bank y) (line r)
  mark : x (line r)=true

variable {x : Row} {r y : Nat}

theorem halves (r y s z : Nat) :
    (∀ j<20, seed r y j=seed s y j) ∧ (∀ j≥20, seed r y j=seed r z j) := by
  constructor
  · intro j h;rw [seed,seed,if_pos h,if_pos h]
  intro j h;rw [seed,seed,if_neg (by omega),if_neg (by omega)]

theorem leftTail (r y : Nat) (j : Int) (hj : j< -35-2048*(y:Int)) :
    seed r y j=ink j := by
  rw [seed,if_pos (by omega),bank,Contact.place,west _ _ (by unfold edge;omega),ink,ink]
  simp only [show (j+512*(y:Int))%2=0 ↔ j%2=0 by omega]

theorem rightTail (r y : Nat) (j : Int) (hj : line r<j) : seed r y j=false := by
  rw [seed,if_neg (by unfold line at hj;omega),decide_eq_false (by omega)]

theorem setup (r y : Nat) : Ready (seed r y) r y := by
  constructor
  · intro j hj
    rw [seed]
    split
    · rfl
    rw [decide_eq_false (by omega),bank,Contact.place,(Balance.loaded y).blank _ (by omega)]
  rw [seed,if_neg (by unfold line;omega),decide_eq_true rfl]

theorem Ready.blank (h : Ready x r y) (j : Int) (lo : 20-512*(y:Int)≤j)
    (hi : j<line r) : x j=false := by
  rw [h.west _ hi,bank,Contact.place,(Balance.loaded y).blank _ (by omega)]

theorem Ready.lower (h : Ready x r y) (t : Nat) (j : Int) (hi : j<line r-t) :
    run x t j=run (bank y) t j :=
  light_cone (fun _ _ b => h.west _ (by omega))

theorem Ready.front (h : Ready x r y) (t : Nat)
    (ok : 2*t≤512*r+512*y) :
    run x t (line r-t)=true ∧
      ∀ j, 20-512*(y:Int)+t≤j → j<line r-t → run x t j=false := by
  induction t with
  | zero =>
    simp only [Int.natCast_zero,Int.sub_zero,Int.add_zero,run]
    exact ⟨h.mark,h.blank⟩
  | succ t ih =>
    obtain ⟨m,b⟩ := ih (by omega)
    have a : 20-512*(y:Int)+t≤line r-↑(t+1:Nat)-1 := by unfold line;omega
    constructor
    · rw [run,Rule30.step,b _ a (by omega),b _ (by omega) (by omega),
          show line r-↑(t+1:Nat)+1=line r-t by omega,m]
      rfl
    intro j lo hi
    rw [run,Rule30.step,b _ (by omega) (by omega),b _ (by omega) (by omega),
        b _ (by omega) (by omega)]
    rfl

theorem Ready.step (h : Ready x (r+1) (y+1)) : Ready (run x 512) r y := by
  constructor
  · intro j hj
    rw [h.lower _ _ (by unfold line at *;omega),bank,Contact.go,decrease]
    rfl
  rw [show line r=line (r+1)-↑(512:Nat) by unfold line;omega]
  exact (h.front 512 (by omega)).1

theorem Ready.many (h : Ready x r y) (i : Nat) (a : i≤r) (b : i≤y) :
    Ready (run x (512*i)) (r-i) (y-i) := by
  induction i with
  | zero => simpa [run] using h
  | succ i ih =>
    have p := ih (by omega) (by omega)
    rw [show r-i=r-(i+1)+1 by omega,show y-i=y-(i+1)+1 by omega] at p
    rw [Nat.mul_succ,run_add]
    exact p.step

theorem live (r y i : Nat) (a : i≤r) (b : i≤y) :
    Ready (run (seed r y) (512*i)) (r-i) (y-i) := (setup r y).many i a b

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
