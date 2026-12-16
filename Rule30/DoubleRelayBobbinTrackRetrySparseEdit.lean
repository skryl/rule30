import Rule30.DoubleRelayBobbinTrackRetrySparseAlarm

/-! One genuine in-flight intervention, at any chosen distance
upstream of a sparse tick. The first possible column difference
is that tick, with the reader at exactly its unedited state. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (g : Nat) (x : Row) (T d : Nat)

def edited := Queue.Flare.Copy.flip (run x (T-d)) (↑g-↑d)
def changed (t : Nat) : Bool :=
  if t<T-d then run x t ↑g else run (edited g x T d) (t-(T-d)) ↑g

theorem singleton (i : Int) : edited g x T d i≠run x (T-d) i ↔ i=↑g-↑d := by
  simp [edited,Queue.Flare.Copy.flip]

theorem front : Rightmost (edited g x T d) (run x (T-d)) (↑g-↑d) := by
  refine ⟨(singleton ..).mpr rfl,fun i a => ?_⟩
  exact Decidable.byContradiction (fun k => (Int.ne_of_gt a) ((singleton ..).mp k))

theorem before (t : Nat) (a : t<T) :
    changed g x T d t=trace g x t := by
  unfold changed trace
  split
  · rfl
  next h =>
    have v := ((front g x T d).after (t-(T-d))).2 ↑g (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : T-d≤t)] at v

theorem contact (l : d≤T) : changed g x T d T=(!trace g x T) := by
  rw [changed,if_neg (by omega),show T-(T-d)=d by omega]
  have v := ((front g x T d).after d).1
  rw [←run_add,Nat.sub_add_cancel l,Int.sub_add_cancel] at v
  exact Bool.eq_not_of_ne v

variable (p : CTS.Program) (n : Nat)

theorem prior {C D : Column}
    (h : ∀u,u<tick p g (3*n+1) → D u=C u) : reg p g D n=reg p g C n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (depends p g ?_).1
    intro i b
    have r := (ordered p g i).1
    have a : tick p g (3*i+2)<tick p g (3*(n+1)+1) :=
      Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _
    rw [pair,pair,h _ (Nat.lt_trans r a),h _ a]

theorem formula (t : Nat) (b : Bool × Bool) :
    let m := phase (3*n) (t/(Queue.panel p).P)
    trit p g n b t=
      (if b.1 ^^ expected p g (3*n+1) m then some true
      else if b.2 ^^ expected p g (3*n+2) m then some false else none) := by
  simp [trit,atSite,inspect,compareAt,Nat.ne_of_gt (ordered p g n).1]

def swap : Option Bool → Option Bool
  | some true => some true
  | some false => none
  | none => some false

theorem first_flip (t : Nat) (a b c : Bool) :
    trit p g n (!a,b) t=some true ↔ trit p g n (a,c) t≠some true := by
  rw [formula,formula]
  cases a <;> cases expected p g (3*n+1) (phase (3*n) (t/(Queue.panel p).P)) <;> simp

theorem second_flip (t : Nat) (a b : Bool) :
    trit p g n (a,!b) t=swap (trit p g n (a,b) t) := by
  rw [formula,formula]
  dsimp only
  split
  · rfl
  cases b <;> cases expected p g (3*n+2) (phase (3*n) (t/(Queue.panel p).P)) <;> rfl

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X

theorem after_input (h : w.length<n) :
    reg p g F n=.after (actual p w n) := by
  rw [←physical]
  have u := ready p g w n
  cases k : reg p g (Queue.Diagonal.column (seat g X)) n with
  | before f =>
    rw [k] at u
    exact False.elim (Nat.not_le_of_gt h u.1)
  | after c =>
    rw [k] at u
    exact congrArg State.after u

theorem flip_high (h : w.length<n) (l : d≤tick p g (3*n+1)) :
    let C := changed g X (tick p g (3*n+1)) d
    reg p g C n=reg p g F n ∧
      (answer p g C n=some true ↔ (tape p w n).head?≠some true) := by
  intro C
  have z : reg p g C n=reg p g F n := prior g p n (before g X _ d)
  refine ⟨z,?_⟩
  rw [←read_raw p g w n,answer,answer,z,after_input _ _ _ _ h]
  change trit _ _ _ (pair p g n C) _=some true ↔ trit _ _ _ (pair p g n F) _≠some true
  unfold C pair
  rw [contact _ _ _ _ l]
  exact first_flip ..

theorem flip_low (h : w.length<n) (l : d≤date p g n) :
    let C := changed g X (date p g n) d
    reg p g C n=reg p g F n ∧ answer p g C n=swap (tape p w n).head? := by
  intro C
  have a := (ordered p g n).1
  have z : reg p g C n=reg p g F n := prior g p n
    (fun i k => before g X _ d i (Nat.lt_trans k a))
  refine ⟨z,?_⟩
  rw [←read_raw p g w n,answer,answer,z,after_input _ _ _ _ h]
  change trit _ _ _ (pair p g n C) _=swap (trit _ _ _ (pair p g n F) _)
  unfold C pair
  rw [before g X (date p g n) d _ a,show tick p g (3*n+2)=date p g n by rfl,contact _ _ _ _ l]
  exact second_flip ..

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
