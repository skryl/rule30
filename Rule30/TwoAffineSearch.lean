import Rule30.TwoAffinePrune

/-! Choose a common exit for each flag pair and live trit. A candidate
must realize the step at every grid point with these same flags. -/
namespace Rule30.Two.Affine
set_option Elab.async false

namespace Search
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three

variable {Q : Type} {d : Nat} {p : Q → Instr Q} {z : Plan Q d}

abbrev Node (d : Nat) := Fin (d+1) × State × Bool × Bool
abbrev Mask (d : Nat) := List (Node d)

def nodes (d : Nat) : Mask d :=
  (List.ofFn (fun j : Fin (d+1) => j)).flatMap fun j =>
    [0,1].flatMap fun q =>
      [(j,q,false,false),(j,q,false,true),(j,q,true,false),(j,q,true,true)]

theorem complete {q : State} (j : Fin (d+1)) (a b : Bool) (e : q≠2) :
    (j,q,a,b)∈nodes d := by
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  rcases ((show ∀ r : State, r≠2 → r=0 ∨ r=1 by decide) q e) with rfl|rfl
  all_goals cases a <;> cases b <;> simp

def following (j : Fin (d+1)) := Schedule.loc d (j.val+1)

def restrict (z : Plan Q d) (m : Mask d) (j : Fin (d+1)) : Layout Q :=
  {z j with guard := fun q x y => decide ((j,q,x,y)∈m)}

def Good (p : Q → Instr Q) (z : Plan Q d) (m : Mask d) (n : Node d) (r : State) :=
  let f := (z n.1).frame n.2.1
  ∀ a b : Fin 3, pos a.val=n.2.2.1 → pos b.val=n.2.2.2 →
    ¬stopped p (f.atBank a b) ∧
    Target p (restrict z m (following n.1)) r
      ((z n.1).ux.run a) ((z n.1).uy.run b) (step p (f.atBank a b))

variable [DecidableEq Q]

instance (p : Q → Instr Q) (z : Plan Q d) (m : Mask d) (n : Node d) (r : State) :
    Decidable (Good p z m n r) := by
  unfold Good Target Layout.enabled stopped
  infer_instance

def viable (p : Q → Instr Q) (z : Plan Q d) (m : Mask d) (n : Node d) : Bool :=
  decide (Good p z m n 0 ∨ Good p z m n 1 ∨ Good p z m n 2)

def live (p : Q → Instr Q) (z : Plan Q d) := Prune.solve (viable p z) (nodes d)

def pick (p : Q → Instr Q) (z : Plan Q d) (m : Mask d) (n : Node d) : State :=
  if Good p z m n 0 then 0 else if Good p z m n 1 then 1
  else if Good p z m n 2 then 2 else n.2.1

theorem pick_good (n : Node d) (h : n∈live p z) :
    Good p z (live p z) n (pick p z (live p z) n) := by
  have v : viable p z (live p z) n=true :=
    Prune.sound _ _ _ (Nat.le_refl _) _ h
  unfold viable at v
  have g := of_decide_eq_true v
  unfold pick
  split
  · assumption
  split
  · assumption
  split
  · assumption
  rcases g with g|g|g
  all_goals contradiction

def plan (p : Q → Instr Q) (z : Plan Q d) : Plan Q d :=
  let m := live p z
  fun j => {restrict z m j with dispatch := fun x =>
    ⟨pick p z m (j,0,x,false),pick p z m (j,1,x,false),
     pick p z m (j,0,x,true),pick p z m (j,1,x,true)⟩}

theorem next (p : Q → Instr Q) (z : Plan Q d) (j : Fin (d+1))
    {q : State} (h : q≠2) (a b : Nat) :
    (plan p z j).next q a b=pick p z (live p z) (j,q,pos a,pos b) := by
  unfold Layout.next
  rcases ((show ∀ r : State, r≠2 → r=0 ∨ r=1 by decide) q h) with rfl|rfl
  all_goals cases pos b <;> rfl

theorem valid (p : Q → Instr Q) (z : Plan Q d) : Valid p (plan p z) := by
  intro j q a b h
  have e : (j,q,pos a,pos b) ∈ live p z := of_decide_eq_true h.2
  have g := pick_good _ e a b rfl rfl
  rw [next p z j h.1]
  exact g

end Search

end Rule30.Two.Affine
