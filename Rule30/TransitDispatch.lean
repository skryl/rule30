import Rule30.TransitReturnExact

/-!
One controller may request a different full register operation in every
state. Two restored cells between controller and data suffice to remove
all couplings between these tables at zero clock residue. One is too few
in general, even without fixing a clock residue.
-/
namespace Rule30.Controlled.Exact.Lift.Dispatch
open Arithmetic Codes

variable {n m : Nat} {f : Transform} {u : Tape → Transform} {b : Tape → Test}

def Reads (n : Nat) {α : Type} (b : Tape → α) :=
  ∀ x y, Agree n x y → b x = b y

def choose (n : Nat) (b : Tape → Test) : Test := fun x => b x (shift (n+2) x)

theorem choose_small (d : Reads n b) (e : ∀ x, Small m (b x)) :
    Small (n+2+m) (choose n b) := by
  intro x y h
  rw [choose,choose,d x y (fun i lt => h i (by omega))]
  exact e y _ _ (split.mp h).2

theorem choose_delta (d : Reads n b) (i : Nat) :
    delta (n+2+i) (choose n b) = choose n (fun x => delta i (b x)) := by
  funext x
  have e : Agree n (Transit.Integrals.flip x (n+2+i)) x := by
    intro j lt
    simp [Transit.Integrals.flip,show j ≠ n+2+i by omega]
  have a : shift (n+2) (Transit.Integrals.flip x (n+2+i)) =
      Transit.Integrals.flip (shift (n+2) x) i := by
    funext j
    simp [shift,Transit.Integrals.flip]
  rw [delta,choose,choose,d _ _ e,a]
  rfl

theorem choose_delta_small (d : Reads n b) (i : Nat) :
    Reads n (fun x => delta i (b x)) :=
  fun x y e => congrArg (delta i) (d x y e)

theorem choose_legal (d : Reads n b) (h : ∀ x, Admissible m (b x)) :
    Admissible (n+2+m) (choose n b) := by
  induction m using Nat.strongRecOn generalizing b with
  | ind m ih =>
    have s := choose_small d (fun x => (h x).small)
    match m with
    | 0 =>
      apply no_last
      intro x y e
      rw [choose,choose,d x y (fun i lt => e _ (by omega))]
      exact (h y).small _ _ (fun _ lt => by omega)
    | 1 =>
      refine ⟨s,?_⟩
      rw [show n+1+1=n+2+0 by omega,choose_delta d]
      apply no_last
      intro x y e
      rw [choose,choose,d x y e]
      exact small_delta (h y).small _ _ (fun _ lt => by omega)
    | i+2 =>
      refine ⟨s,?_⟩
      change Admissible (n+2+i) (delta (n+2+(i+1)) (choose n b))
      rw [choose_delta d]
      exact ih i (by omega) (choose_delta_small d _) (fun x => (h x).2)

/-- Controller moves by f on the first n cells, then there are two restored
spacers, then all following cells run the table selected by the old state. -/
def action (n : Nat) (f : Transform) (u : Tape → Transform) : Transform :=
  fun x i => if i<n then f x i else if i<n+2 then x i
    else u x (shift (n+2) x) (i-(n+2))

theorem tri (t : Unitriangular f) (d : Reads n u) (l : ∀ x, Unitriangular (u x)) :
    Unitriangular (action n f u) := by
  intro x y i e
  unfold action
  by_cases hi : i<n
  · rw [if_pos hi,if_pos hi];exact t x y i e
  rw [if_neg hi,if_neg hi]
  by_cases hi' : i<n+2
  · rw [if_pos hi',if_pos hi']
  rw [if_neg hi',if_neg hi',d x y (fun j lt => e j (by omega))]
  have a := l y (shift (n+2) x) (shift (n+2) y) (i-(n+2)) (fun j lt =>
    e (n+2+j) (by omega))
  simpa only [shift,Nat.add_sub_of_le (by omega : n+2 ≤ i)] using a

theorem low (n : Nat) (f : Transform) (u : Tape → Transform) : Same n (action n f u) f :=
  fun _ _ lt => if_pos lt

theorem high (n j : Nat) (f : Transform) (u : Tape → Transform) :
    toggle (action n f u) (n+2+j) = choose n (fun x => toggle (u x) j) := by
  funext x
  simp only [toggle,action,if_neg (by omega : ¬ n+2+j < n),
    if_neg (by omega : ¬ n+2+j < n+2),Nat.add_sub_cancel_left,choose,shift]

theorem flat (t : Flat n f) (d : Reads n u) (l : ∀ x, Flat m (u x)) :
    Flat (n+2+m) (action n f u) := by
  intro i lt
  by_cases hi : i<n
  · exact ((low n f u).symm.flat t) i hi
  by_cases hj : i<n+2
  · rw [show toggle (action n f u) i = (fun _ => false) by
      funext x;simp [toggle,action,hi,hj]]
    exact zero _
  let j := i-(n+2)
  rw [show i = n+2+j by unfold j;omega,high]
  exact choose_legal (fun x y e => congrArg (fun v => toggle v j) (d x y e))
    (fun x => l x j (by unfold j;omega))

end Rule30.Controlled.Exact.Lift.Dispatch
