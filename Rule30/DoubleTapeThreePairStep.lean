import Rule30.DoubleTapeThreePairSource

/-! The half-step carries a single reply. Both instruction orders
meet at the same clock boundary and yield the same updated amounts,
with the chosen label depending on both replies. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

namespace Machine
open Schedule (loc)

variable {d i a b : Nat} {p : Plan d} {q : State}

theorem x_step (j : Label d) (u : Bool) (k : Bool → Label d) (x y : Nat)
    (e : table p j=actX u k) :
    Two.step (table p) ⟨j,x,y⟩=⟨k (seen u x),update u x,y⟩ := by
  rw [Two.step,e]
  cases u <;> cases x <;> simp [actX,update,seen]

theorem y_step (j : Label d) (u : Bool) (k : Bool → Label d) (x y : Nat)
    (e : table p j=actY u k) :
    Two.step (table p) ⟨j,x,y⟩=⟨k (seen u y),x,update u y⟩ := by
  rw [Two.step,e]
  cases u <;> cases y <;> simp [actY,update,seen]

def before (p : Plan d) (a b : Nat) (q : State) (i : Nat) : Config (Label d) :=
  ⟨.ready (loc d i) (visit p a b q i),X p a i,Y p b i⟩

def mid (p : Plan d) (a b : Nat) (q : State) (i : Nat) : Config (Label d) :=
  let k := Label.second (loc d i) (visit p a b q i)
  if (line p i).yFirst (visit p a b q i) then
    ⟨k (B p b i),X p a i,Y p b (i+1)⟩
  else
    ⟨k (A p a i),X p a (i+1),Y p b i⟩

private theorem highX (b : Bool) (k : Bool → Label d) : actX b k≠.halt := by
  cases b <;> simp [actX]
private theorem highY (b : Bool) (k : Bool → Label d) : actY b k≠.halt := by
  cases b <;> simp [actY]

theorem done : stopped (table p) (before p a b q i) ↔ visit p a b q i=2 := by
  simp only [stopped,before,table]
  split
  · exact iff_of_true rfl (by assumption)
  refine iff_of_false ?_ (by assumption)
  split
  · exact highY _ _
  exact highX _ _

theorem live : ¬stopped (table p) (mid p a b q i) := by
  unfold stopped mid
  dsimp only
  split <;> simp only [table] <;> split
  all_goals first | exact highX _ _ | exact highY _ _

theorem first (h : visit p a b q i≠2) :
    Two.step (table p) (before p a b q i)=mid p a b q i := by
  dsimp only [before,mid]
  split
  · exact y_step _ (line p i).incY (Label.second _ _) _ _ (by
      rw [table,if_neg h,if_pos (by assumption)];rfl)
  exact x_step _ (line p i).incX (Label.second _ _) _ _ (by
    rw [table,if_neg h,if_neg (by assumption)];rfl)

theorem second (h : visit p a b q i≠2) :
    Two.step (table p) (mid p a b q i)=before p a b q (i+1) := by
  let j := loc d i
  let v := visit p a b q i
  have u : route p j v (A p a i) (B p b i)=.ready (loc d (i+1)) (visit p a b q (i+1)) := by
    rw [turn h,route,Schedule.loc.next]
    rfl
  rw [before,←u]
  dsimp only [mid]
  split
  · exact x_step _ (line p i).incX (fun x => route p j v x (B p b i)) _ _ (by
      rw [table,if_pos (by assumption)];rfl)
  exact y_step _ (line p i).incY (route p j v (A p a i)) _ _ (by
    rw [table,if_neg (by assumption)];rfl)

end Machine

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
