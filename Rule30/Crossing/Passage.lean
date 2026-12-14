import Rule30.Crossing.Tape

/-!
All write sites are on the same ordinary Rule 30 orbit. The complete
left program returns every 28 ticks. This includes the 42-cell block
that supplies a fresh pair of destinations and all later blocks.
-/
namespace Rule30.PhaseReader.Memory.Route.Switch
open Packet Plan.Packed Routing Strip

abbrev Pair := Bool × Bool
def field := Tape.field block
def seed (u v : Bool) : Row := fun i =>
  if i < 0 then field i else (packet u v).testBit i.toNat
def Frame (x : Row) (s : Pair) := Same x field 0 ∧ bank x s.1 s.2
def gate (s : Pair) (a b c : Bool) : Pair :=
  let m := message s.1 s.2 a b c
  (low s.1 m, high s.1 m)
def next (s : Pair) := gate s false false false
def state (s : Pair) : Nat → Pair
  | 0 => s
  | n+1 => next (state s n)

def stage (x : Row) (k : Nat) := atSite (front x (28*k)) (-42*k)

variable {x : Row} {s : Pair}

theorem stage_zero (x : Row) : stage x 0 = x := by funext i;simp [stage,atSite,front,run]

theorem stage_step (x : Row) (k : Nat) :
    stage x (k+1) = block.turn (stage x k) := by
  rw [stage,Connect.turn_eq,stage,Connect.local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x (28*(k+1)) (-42*↑(k+1)+i) =
    front x (28*k+28) (-42*↑k+(-(42:Int)+i))
  rw [show 28*(k+1)=28*k+28 by omega]
  congr 1;omega

theorem stage_add (x : Row) (m n : Nat) :
    stage x (m+n) = stage (stage x m) n := by
  rw [stage,stage,stage,Connect.local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite,Nat.mul_add]
  congr 1;omega

theorem Frame.given (h : Frame x s) :
    block.Present x ∧ Same (block.turn x) field 0 :=
  Tape.supplied safe (by decide) h.1

theorem Frame.supply (h : Frame x s) :
    bank (atSite (front x 5) (-42)) true true := preloaded h.given.1

theorem Frame.move (h : Frame x s) (a b c : Bool) :
    Frame (deliver x a b c) (gate s a b c) := by
  obtain ⟨p,q⟩ := h.given
  exact ⟨fun i hi => (restored p h.2 a b c i hi).symm.trans (q i hi),
    delivered p h.2 a b c⟩

theorem Frame.step (h : Frame x s) : Frame (block.turn x) (next s) := by
  rw [← ordinary];exact h.move false false false

theorem Frame.all (h : Frame x s) (k : Nat) : Frame (stage x k) (state s k) := by
  induction k with
  | zero => rw [stage_zero];exact h
  | succ k ih => rw [stage_step];exact ih.step

theorem init (u v : Bool) : Frame (seed u v) (u,v) := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem right (u v : Bool) (i : Int) (hi : 5 < i) : seed u v i = false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show packet u v < 2^6 by cases u <;> cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem direct (u v : Bool) :
    seed u v 0 = u ∧ seed u v 4 = v ∧
    ∀ i : Int, i ≠ 0 → i ≠ 4 → seed u v i = seed false false i := by
  have p := (init u v).2.cells
  refine ⟨p.1,p.2.2.2.2.1,?_⟩
  intro i ne nx
  by_cases gt : 5 < i
  · rw [right _ _ _ gt,right _ _ _ gt]
  rw [seed,seed]
  split
  · rfl
  have tab : ∀ a b : Bool, ∀ j : Fin 6, j.val ≠ 0 → j.val ≠ 4 →
      (packet a b).testBit j.val = (packet false false).testBit j.val := by decide +kernel
  exact tab u v ⟨i.toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

theorem fixed_tails :
    ∃ start period : Nat, 0 < period ∧ start + period ≤ 42+2^56 ∧
      ∀ u v : Bool,
        (∀ i : Int, i ≤ -(start:Int) →
          seed u v (i-period) = seed u v i ∧ seed u v i = seed false false i) ∧
        (∀ i : Int, 5 < i → seed u v i = false) := by
  obtain ⟨a,b,lo,lt,le,eq⟩ := Tape.finite safe (by decide)
  change 42 ≤ a at lo
  refine ⟨a,b,lt,le,fun u v => ⟨?_,right u v⟩⟩
  intro i hi
  rw [seed,seed,seed,if_pos (by omega),if_pos (by omega)]
  exact ⟨eq _ hi,(if_pos (by omega)).symm⟩

theorem table (u v : Bool) : next (u,v) = (!(u && v), u || !v) := by
  cases u <;> cases v <;> decide

theorem cycle (s : Pair) (n : Nat) :
    state s (n+4) = state s (n+1) := by
  simp only [state]
  generalize state s n = p
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> decide

theorem image (s : Pair) (a b c : Bool) (m : Nat) :
    state (gate s a b c) (3*m) = gate s a b c := by
  have e : gate s a b c = next (s.1,s.2 ^^ a ^^ b ^^ c) := by
    obtain ⟨u,v⟩ := s
    cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> decide
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3*(m+1)=3*m+2+1 by omega,state,state,state,ih,e]
    generalize s.1 = u
    generalize (s.2 ^^ a ^^ b ^^ c) = v
    cases u <;> cases v <;> decide

theorem rotation (m : Nat) :
    state (true,true) (3*m) = (true,true) ∧
    state (true,true) (3*m+1) = (false,true) ∧
    state (true,true) (3*m+2) = (true,false) := by
  have h : state (true,true) (3*m) = (true,true) :=
    image (true,false) false false false m
  exact ⟨h,by rw [state,h];rfl,by rw [state,state,h];rfl⟩

end Rule30.PhaseReader.Memory.Route.Switch
