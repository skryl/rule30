import Rule30.TrackSpoolSpindleWatchFourRailFifoBranch

/-!
A special 34-tick carrier for the live and edited trajectories of
[01, ε]. Its two plates are the same at every step. Under this
schedule, 1 writes 01, 01 becomes 1, 00 becomes 0, and 0 empties.
An optional bank of n identity plates before each step delays
the next read by 14*n ticks, preserving the physical word throughout.
The all-program compiler is separate.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
open StripPlan (Part)
open StripPlan.Ring (field Regular)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 17000
set_option maxHeartbeats 11000000
set_option Elab.async false

def a : Part := ⟨21,13,0x13a761,by decide,by decide⟩
def first : Map := lookup 0xf422d
def update : Map := lookup 0x1aa300
def plan (n i : Nat) :=
  if i%(n+2)=n then a else if i%(n+2)=n+1 then gate 3 else gate 5
def duration (n : Nat) := 14*n+34
def shift (n : Nat) := 24*n+55
def seed (n : Nat) (q : Q) : Row := fun i => if i<0 then field (plan n) 0 (-1-i).toNat
  else if i<15 then (word q).testBit i.toNat else false
def Live (x : Row) (j : Int) (n i : Nat) (q : Q) :=
  Port x j q ∧ StripPlan.Ring.Loaded x j (plan n) i

theorem firstCheck : ∀q : Q,∀u : Fin 32,
    advance (2^21*(32768*u.val+word q)+a.code) 13%32768=word (first q) := by
  decide +kernel

theorem secondCheck : (∀q : Q,action 3 (first q)=update q) ∧
    update 2=4 ∧ update 4=2 ∧ update 3=1 ∧ update 1=0 ∧ update 0=0 := by
  decide +kernel

theorem positive (n : Nat) : StripPlan.Ring.Positive (plan n) := by
  intro i
  rw [plan]
  split
  · decide
  split <;> decide

theorem cycle (n : Nat) : StripPlan.Ring.Eventual (plan n) 0 (n+2) := by
  refine ⟨by omega,?_⟩
  intro i _
  rw [plan,plan,Nat.add_mod_right]

theorem regular (n : Nat) : Regular (field (plan n) 0) :=
  StripPlan.Ring.regularField (cycle n) 0

variable {x : Row} {j : Int} {n i : Nat} {q : Q}

theorem loaded (n : Nat) (q : Q) : Live (seed n q) 0 n 0 q := by
  constructor
  · intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro i
  rw [seed,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]

theorem Live.idle (h : Live x j n i q) (l : i<n) :
    Live (frame x 14) (j-24) n (i+1) q := by
  have f : plan n i=gate 5 := by
    rw [plan,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_neg (by omega)]
  have v := h.2.ready (positive n) 1
  rw [StripPlan.Ring.parts,StripPlan.Ring.parts,f] at v
  have p := (tick h.1 v).1
  rw [(by decide : ∀q,action 5 q=q)] at p
  have b := h.2.next (positive n) (by
    rw [f]
    intro r w
    change r+24<28 at w
    exact h.1.clear r (by omega))
  rw [f] at b
  exact ⟨p,b⟩

theorem Live.hold (h : Live x j n i q) (k : Nat) (l : i+k≤n) :
    Live (frame x (14*k)) (j-↑(24*k:Nat)) n (i+k) q := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.sub_zero,Nat.add_zero]
    exact h
  | succ k ih =>
    rw [show 14*(k+1)=14*k+14 by omega,Ruler.add,
      show j-↑(24*(k+1):Nat)=j-↑(24*k:Nat)-24 by omega,←Nat.add_assoc]
    exact (ih (by omega)).idle (by omega)

theorem Live.step (h : Live x j n n q) :
    Port (frame x 13) (j-21) (first q) ∧ Live (frame x 34) (j-55) n 0 (update q) := by
  have m : plan n n=a := by rw [plan,Nat.mod_eq_of_lt (by omega),if_pos rfl]
  have e : plan n (n+1)=gate 3 := by
    rw [plan,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_pos rfl]
  obtain ⟨u,v⟩ := Burst.room h.1 (facts.1 q).1 5
  have s := h.2.ready (positive n) 1
  rw [StripPlan.Ring.parts,StripPlan.Ring.parts,m] at s
  have g := HiddenTile.Pace.join s.first v a.bound
  have b : Port (frame x 13) (j-21) (first q) :=
    (steps g 13).trim (Nat.le_refl _) (firstCheck q u)
  have z := h.2.next (positive n) (by
    rw [m]
    intro i l
    change i+21<26 at l
    exact h.1.clear i (by omega))
  rw [m] at z
  have f : StripPlan.Ring.Loaded (frame x 13) (j-21) (plan n) (n+1) := z
  have t := f.ready (positive n) 1
  rw [StripPlan.Ring.parts,StripPlan.Ring.parts,e] at t
  have p := (tick b t).1
  have d := f.next (positive n) (by
    rw [e]
    intro i l
    change i+34<42 at l
    exact b.clear i (by omega))
  rw [e] at d
  refine ⟨b,?_⟩
  rw [show (34:Nat)=13+21 by decide,Ruler.add,show j-55=j-21-34 by omega]
  rw [secondCheck.1] at p
  refine ⟨p,?_⟩
  intro i
  have g := (cycle n).wave i (u:=0) (by decide)
  have y := (cycle n).2 0 (by decide)
  rw [Nat.zero_add] at g y
  have d' : StripPlan.Ring.Loaded (frame (frame x 13) 21) (j-21-34) (plan n) (n+2) := d
  rw [d',field,field,g,y]

theorem Live.next (h : Live x j n 0 q) :
    Live (frame x (duration n)) (j-↑(shift n)) n 0 (update q) := by
  have b := h.hold n (by omega)
  rw [Nat.zero_add] at b
  rw [duration,Ruler.add,shift,show j-↑(24*n+55:Nat)=j-↑(24*n:Nat)-55 by omega]
  exact b.step.2

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
