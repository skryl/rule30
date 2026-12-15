import Rule30.TwoReachTrim

/-!
Only label/displacement triples in the intersection of two Manhattan
balls need to be considered as midpoints. A terminal query has no
specified final point so only the forward ball is used.
-/
namespace Rule30.Two.Reach.Local
open Paths (Atom Place read)
open Pulse.Five (Formula)
open Ray (Label Table State)

variable {m i j x y : Nat} {a b c : Place m} {s : State m}

/-- With a fixed target test that exact endpoint. Otherwise test HALT. -/
def selected (p : Table m) (b : Place m) : Option (Place m) → Prop
  | some z => z=b
  | none => p b.pc=.halt

def distance (a b : Place m) := (b.dx-a.dx).natAbs+(b.dy-a.dy).natAbs

theorem triangle (u : distance a b≤i) (v : distance b c≤j) :
    distance a c≤i+j := by
  have step (r s t : Int) : (t-r).natAbs≤(s-r).natAbs+(t-s).natAbs := by
    rw [show t-r=(s-r)+(t-s) by omega]
    exact Int.natAbs_add_le _ _
  unfold distance at *
  have f := step a.dx b.dx c.dx
  have g := step a.dy b.dy c.dy
  omega

theorem one (a : Place m) (e : Paths.Edge m) : distance a (Paths.shift a e)≤1 := by
  rcases e with ⟨d,q⟩
  cases d <;> simp [Paths.shift,distance] <;> omega

def translate (a b : Place m) : Place m := ⟨b.pc,a.dx+b.dx,a.dy+b.dy⟩

def fits (b : Place m) (j : Nat) : Option (Place m) → Bool
  | none => true
  | some z => decide (distance b z≤j)

def midpoints (a : Place m) (i j : Nat) (z : Option (Place m)) :=
  ((vertices m i).map (translate a)).filter (fun b => decide (distance a b≤i) && fits b j z)

theorem member (u : distance a b≤i) {z : Option (Place m)} (v : fits b j z=true) :
    b ∈ midpoints a i j z := by
  let d : Place m := ⟨b.pc,b.dx-a.dx,b.dy-a.dy⟩
  have l : Inside d i := by
    unfold distance at u
    simp only [Inside,d]
    omega
  rw [midpoints,List.mem_filter,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨d,l.member (Nat.le_refl _),?_⟩,u,v⟩
  simp only [translate,d,show a.dx+(b.dx-a.dx)=b.dx by omega,
    show a.dy+(b.dy-a.dy)=b.dy by omega]

theorem volume_bound (a : Place m) (i j : Nat) (z : Option (Place m)) :
    (midpoints a i j z).length≤volume m i := by
  rw [midpoints,← count,← List.length_map (f:=translate a) (as:=vertices m i)]
  exact List.length_filter_le _ _

/-- Ignore displacement when the final test only cares about the label. -/
def nextLabel (a : Place m) (q : Label m) :=
  someTrue Paths.moves fun d =>
    .both (.atom (.entry a.pc (d,q))) (.atom (Paths.flag a d))

theorem nextLabel_eval (p : Table m) (u : Paths.Realizes a s x y) (q : Label m) :
    Formula.eval (read p x y) (nextLabel a q)=true ↔ q=(Paths.chosen p s).2 := by
  rw [nextLabel,some_eval]
  constructor
  · rintro ⟨d,_,v⟩
    rw [Formula.eval,Bool.and_eq_true] at v
    exact congrArg Prod.snd ((u.valid p (d,q)).mp v)
  intro e
  let d := (Paths.chosen p s).1
  refine ⟨d,by cases d <;> decide,?_⟩
  rw [Formula.eval,Bool.and_eq_true]
  exact (u.valid p (d,q)).mpr (by rw [e])

def haltNext (a : Place m) :=
  someTrue (Paths.labels m) fun q => .both (nextLabel a q) (.atom (.terminal q))

theorem haltNext_eval (p : Table m) (u : Paths.Realizes a s x y) :
    Formula.eval (read p x y) (haltNext a)=true ↔
      p (Paths.shift a (Paths.chosen p s)).pc=.halt := by
  rw [haltNext,some_eval]
  constructor
  · rintro ⟨q,_,v⟩
    rw [Formula.eval,Bool.and_eq_true,nextLabel_eval p u,Formula.eval,Paths.read,decide_eq_true_eq] at v
    rw [v.1] at v
    exact v.2
  intro h
  let q := (Paths.chosen p s).2
  refine ⟨q,List.mem_ofFn.mpr ⟨q,rfl⟩,?_⟩
  rw [Formula.eval,Bool.and_eq_true,nextLabel_eval p u,Formula.eval,Paths.read,decide_eq_true_eq]
  exact ⟨rfl,h⟩

end Rule30.Two.Reach.Local
