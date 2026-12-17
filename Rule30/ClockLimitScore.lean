import Rule30.ClockLimitStation

/-!
Complete threshold comparison without a promise about the input.
Repeat each literal 36 times. This multiplies the delay of one
match by 36, exactly the shift produced by four more blocks.
Separators still flip the state just once.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open Weave (Script score Block duration state width offset)

def expand : Script → Script
  | [] => []
  | none::ws => none::expand ws
  | some b::ws => List.replicate 36 (some b) ++ expand ws

theorem repeated (b s : Bool) (u : Script) (n : Nat) :
    score (List.replicate n (some b)++u) s = n*(b==s).toNat+score u s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,score,Weave.update,Weave.points,ih,Nat.succ_mul]
    omega

theorem exact_score (w : Script) (s : Bool) : score (expand w) s=36*score w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a ws ih =>
    cases a with
    | none => rw [expand,score,score,Weave.update,Weave.points,ih];omega
    | some b =>
      rw [expand,repeated,ih,score,Weave.update,Weave.points];omega

def program (w : Script) := Weave.closed (expand w)
def target (w : Script) (k : Nat) := 1697+Weave.base (expand w)+1224*k
def length (w : Script) (k : Nat) := (target w k+17)/306+1
def finish (w : Script) (k : Nat) := date (target w k) (length w k)
def blocks (w : Script) (k : Nat) := program w++train (length w k)
def origin (w : Script) (k : Nat) := start (program w) (length w k)
def pin (w : Script) (k : Nat) (s : Bool) : Row := fun i =>
  if i=origin w k+957 then s else false
def top (w : Script) (k : Nat) (s : Bool) :=
  Weave.place (pin w k s) (origin w k) (blocks w k)

def seed (w : Script) (k : Nat) (s : Bool) :=
  station (top w k s) (program w) (length w k) (target w k)

theorem span (w : Script) (k : Nat) :
    finish w k+17≤1401*length w k ∧ 4*k≤length w k := by
  unfold finish date length target;omega

theorem valid (w : Script) (k : Nat) (s : Bool) :
    Weave.Loaded (top w k s) (origin w k) (blocks w k) ∧
    top w k s (origin w k+957)=s := by
  refine ⟨Weave.loaded ..,?_⟩
  rw [top,Weave.upper _ _ _ (by omega),pin,if_pos rfl]

theorem timing_score (w : Script) (s : Bool) :
    state (program w) s=false ∧ duration (program w) s=target w (score w s) := by
  have z := Weave.normalized (expand w) s
  rw [exact_score] at z
  refine ⟨z.1,?_⟩
  rw [program,z.2,target]
  omega

theorem reset (w : Script) (k : Nat) :
    (port (program w) (length w k)+finish w k)%34=2 := by
  have z := timing_score w false
  have h := Weave.alignment (blocks w k) false
  rw [blocks,(timing _ _ z.1).1,(timing _ _ z.1).2,z.2] at h
  rw [show Weave.phase false=2 by rfl] at h
  unfold port finish date target
  unfold target at h
  omega

theorem detected (w : Script) (k : Nat) (s : Bool) (h : score w s≤k) :
    Mark (run (seed w k s) (finish w k-1401*(4*(k-score w s)))) 0 := by
  obtain ⟨q,r⟩ := valid w k s
  have a := timing_score w s
  have b := (span w k).2
  exact accepts q r a.1 (by omega) (by rw [a.2];unfold target;omega)

theorem silent (w : Script) (k : Nat) (s : Bool) (h : k<score w s) :
    ¬Rings (seed w k s) := by
  obtain ⟨q,r⟩ := valid w k s
  have a := timing_score w s
  exact rejects q r a.1 (span w k).1 (by rw [a.2];unfold target;omega) (reset w k)

theorem comparison (w : Script) (k : Nat) (s : Bool) :
    Rings (seed w k s) ↔ score w s≤k := by
  constructor
  · intro e
    exact Nat.le_of_not_lt (fun ht => silent _ _ _ ht e)
  intro h
  exact ⟨_,detected w k s h⟩

end Rule30.ClockLimit
