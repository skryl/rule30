import Rule30.RoutingTape

/-!
A seven-state packet and two equally timed permutations. The two
commands each use a long and a short prefix in a different order.
The data is shielded from every subsequent instruction. The tape
left of the data can be specified to infinity.
-/
namespace Rule30.Routing.Seven
open Rule30.Packet Op

abbrev State := Fin 7
def word (s : State) : Nat := [12,44,14,62,35,51,43][s.val]!

def op (b : Bool) : Op :=
  if b then ⟨4,6,59,3⟩ else ⟨12,17,77999,11⟩

def micro (b : Bool) (s : State) : State :=
  if b then [1,0,2,3,5,4,6][s.val]! else [6,5,1,0,2,3,4][s.val]!

set_option maxHeartbeats 3000000 in
theorem safe (b : Bool) : (op b).Safe := by
  constructor
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem transition (b : Bool) (s : State) :
    ∀ r : Fin (2^(op b).reach),
      (op b).gate 6 (word s) (word (micro b s)) r.val = true := by
  cases b <;> decide +revert +kernel

/-- Each pair of elementary commands takes 16 ticks and consumes 23 cells. -/
def tick (x : Row) : Row := fun i => run x 16 (i-7)

def act (b : Bool) (s : State) := micro (!b) (micro b s)

def pull (b : Bool) (y : Row) := (op b).load ((op (!b)).load y)

private theorem translated (x : Row) (t : Nat) (i a : Int) :
    run (fun k => x (k+a)) t i = run x t (i+a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 2 <;> omega

theorem twice (b : Bool) (x : Row) :
    (op (!b)).turn ((op b).turn x) = tick x := by
  funext i
  unfold turn tick
  rw [show (16:Nat) = (op b).ticks+(op (!b)).ticks by cases b <;> decide,run_add]
  simp only [Int.add_sub_assoc]
  rw [translated]
  congr 1
  cases b <;> simp [op] <;> omega

variable {b : Bool} {s : State} {x y : Row} {n : Nat}

theorem advance (e : LeftEq x (pull b y)) :
    LeftEq (tick x) y ∧ (Has x 0 6 (word s) → Has (tick x) 0 6 (word (act b s))) := by
  have a := readied (safe b) e
  have c := readied (safe (!b)) a.2
  rw [← twice b]
  exact ⟨c.2,fun h => Op.act (safe (!b)) c.1
    (Op.act (safe b) a.1 h (transition b s)) (transition (!b) _)⟩

theorem step_pull (b : Bool) (x : Row) : LeftEq (tick (pull b x)) x :=
  (advance (s:=0) (x:=pull b x) (b:=b) (y:=x) (fun _ _ => rfl)).1

theorem pins (b : Bool) (e : Pins x n y) : Pins (pull b x) (23+n) (pull b y) := by
  have h := preserve (safe b) (preserve (safe (!b)) e)
  rwa [show (op b).width+((op (!b)).width+n) = 23+n by
    cases b <;> simp [op] <;> omega] at h

private theorem match_pair (safe : Op.Safe (op b))
    (cmd : (op b).Present x) (seen : LeftEq ((op b).turn x) y) :
    LeftEq x ((op b).load y) := by
  have k := ready safe y
  intro i hi
  exact recover safe cmd k.1 ((seen.trans k.2.symm).pins (-i).toNat) i (by omega) hi

theorem restore (a : (op b).Present x) (c : (op (!b)).Present ((op b).turn x))
    (h : LeftEq (tick x) y) : LeftEq x (pull b y) := by
  rw [← twice b] at h
  exact match_pair (safe b) a (match_pair (safe (!b)) c h)

/-- A frame following the register left by seven sites every 16 ticks. -/
def frame (x : Row) (k : Nat) : Row := fun i => run x (16*k) (i-7*(k:Int))

theorem frame_zero (x : Row) : frame x 0 = x := by funext i; simp [frame,run]

theorem frame_add (x : Row) (m n : Nat) :
    frame x (m+n) = frame (frame x m) n := by
  funext i
  unfold frame
  rw [Nat.mul_add,run_add]
  simp only [Int.sub_eq_add_neg]
  rw [translated]
  congr 1
  omega

theorem first (x : Row) : frame x 1 = tick x := by
  funext i; simp [frame,tick]

end Rule30.Routing.Seven
