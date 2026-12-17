import Rule30.TrackCanvasRun

/-!
The runtime program is just two alternating gates. Here we solve their
recurrence to predict the experiment and give raw CTS command counts.
No installation or detector calls these formulas.
-/
namespace Rule30.TrackCanvas
open DoubleRelay.Bobbin
open HiddenTile.Holly.Home.Sixteen (Nibble)
open TagRelay.Apex
open TagRelay.Apex.Beacon
open Station
set_option Elab.async false

def state (p : Bool) (v : Nibble) : Nat → Nibble
  | 0 => v
  | k+1 => successor p (state p v k)

theorem advance (p : Bool) (v : Nibble) (k h : Nat) :
    state p v (k+h)=state p (state p v k) h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Nat.add_succ,state,ih,state]

theorem rotateX (p : Bool) (v : Nibble) (k : Nat) :
    Long.state (tables p) (Bank.phase v) (2*k)=Bank.phase (state p v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 from rfl,Long.state,Long.state,ih,tables,
      if_neg (by omega),tables,if_pos (by omega),writeY,writeX,(Bank.inverse _).1,
      (inverse _).2,state]

theorem rotateY (p : Bool) (v : Nibble) (k : Nat) :
    Long.state (tables p) (Bank.phase v) (2*k+1)=yCode (state p v k) := by
  rw [Long.state,rotateX,tables,if_pos (by omega),writeX,(Bank.inverse _).1]

theorem oneRound (p a b : Bool) (k : Nat) :
    state p (initial a b) (k+1)=state p (pending a b) k := by
  rw [Nat.add_comm,advance,show state p (initial a b) 1=pending a b from transfer _ _ _]

theorem loop (k : Nat) : state true (pending true true) k=pending true true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih];rfl

def delay (p a b : Bool) : Nat :=
  if a then if p && !b then 5 else 4 else if b then 4 else 3

theorem drains (p a b : Bool) (k : Nat) :
    state p (pending a b) k=14 ↔ ¬(p && a && b)=true ∧ delay p a b≤k := by
  by_cases l : k<5
  · have d : ∀p a b : Bool,∀n : Fin 5,
        state p (pending a b) n.val=14 ↔ ¬(p && a && b)=true ∧ delay p a b≤n.val :=
      by decide +kernel
    exact d p a b ⟨k,l⟩
  have e : state p (pending a b) 5=(if p && a && b then 7 else 14) := by
    decide +revert +kernel
  have w (n : Nat) : state p 14 n=14 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [state,ih];cases p <;> rfl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤k by omega)
  rw [advance,e]
  split
  · rename_i yes
    have u := (Bool.and_eq_true _ _).mp yes
    obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true _ _).mp u.1
    rw [show (7 : Nibble)=pending true true by rfl,loop]
    exact iff_of_false (by decide) (fun r => r.1 yes)
  rename_i no
  rw [w]
  exact iff_of_true rfl ⟨no,by unfold delay;split <;> split <;> omega⟩

theorem afterHandoff (p a b : Bool) (n : Nat) :
    Long.state (tables p) (Bank.phase (pending a b)) n=5 ↔
      ¬(p && a && b)=true ∧ 2*delay p a b≤n := by
  have u (i : Nibble) : Bank.phase i=5 ↔ i=14 := by decide +revert +kernel
  have v (i : Nibble) : yCode i=5 ↔ i=14 := by decide +revert +kernel
  rcases (by omega : n=2*(n/2) ∨ n=2*(n/2)+1) with h|h
  · conv => lhs;lhs;arg 3;rw [h]
    rw [rotateX,u,drains];exact and_congr_right' (by omega)
  conv => lhs;lhs;arg 3;rw [h]
  rw [rotateY,v,drains];exact and_congr_right' (by omega)

theorem onset (p a b : Bool) (n : Nat) :
    Long.state (tables p) (Bank.phase (initial a b)) n=5 ↔
      ¬(p && a && b)=true ∧ 2+2*delay p a b≤n := by
  by_cases h : n<2
  · have u : ∀p a b : Bool,∀k : Fin 2,
        Long.state (tables p) (Bank.phase (initial a b)) k.val≠5 := by decide +kernel
    exact iff_of_false (u p a b ⟨n,h⟩) (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
  have g := (repeats p).state_eq (Bank.phase (initial a b)) m
  rw [(Long.computed _ _ _).2,(Long.computed _ _ _).2,(Long.computed _ _ _).2] at g
  rw [g,show 2=2*1 by rfl,rotateX,oneRound,state,afterHandoff]
  exact and_congr_right' (by omega)

theorem schedule (p a b : Bool) (t : Nat) :
    Stamp.detector.fires (run (install p a b) t) ↔
      ¬(p && a && b)=true ∧ ∃n,2+2*delay p a b≤n ∧ t=visit n := by
  rw [install,spatial (enters _ _)]
  simp only [onset]
  constructor
  · rintro ⟨n,e,u,v⟩
    exact ⟨u,n,v,e⟩
  rintro ⟨u,n,v,e⟩
  exact ⟨n,e,u,v⟩

theorem late (p a b : Bool) (t : Nat) :
    (∃s,t≤s ∧ Stamp.detector.fires (run (install p a b) s)) ↔ ¬(p && a && b)=true := by
  constructor
  · rintro ⟨s,_,g⟩
    exact ((schedule p a b s).mp g).1
  intro h
  let k := 2+2*delay p a b+t
  exact ⟨visit k,by unfold visit k;omega,(schedule p a b _).mpr ⟨h,k,by unfold k;omega,rfl⟩⟩

end Rule30.TrackCanvas
