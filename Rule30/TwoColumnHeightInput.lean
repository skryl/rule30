import Rule30.TwoColumnHeightSkip

/-! One effective finite installation for every four-label input.
An explicit upper bound replaces the unknown final active stage.
The bound 40 B is sufficient, without any optimality claim. -/
namespace Rule30.Two.Column.Path.Four
open Reach
open Ray (Table State)
variable (p : Table 3) (s : State 3)

def program := prepare p s (capacity s) (40*capacity s)
def row := Stream.encode.row (program p s)

theorem installed : row p s=initial p s (capacity s) :=
  (Path.installed _ _ _ _).mpr (Height.four _ _)

theorem start : (simulation p).Rel s (row p s) := by rw [installed];exact realizes p s

theorem correct : Halts (step p) (stopped p) s ↔ detector.eventually (row p s) :=
  (simulation p).correct (start p s)

theorem single (i j : Nat) (a : detector.fires (run (row p s) i))
    (g : detector.fires (run (row p s) j)) : i=j := by
  rw [installed] at a g
  exact unique p s _ a g

theorem report (h : Nat) :
    (∃ t, tick s.pc (capacity s) h≤t ∧ t<tick s.pc (capacity s) (h+1) ∧
      detector.fires (run (row p s) t)) ↔ First.atStep p s h := by
  rw [installed]
  exact stage p s _ (fits s)

theorem quiet {t : Nat} (l : tick s.pc (capacity s) (40*capacity s)≤t) :
    ¬ detector.fires (run (row p s) t) := by
  intro g
  rw [installed] at g
  obtain ⟨h,u,v⟩ := locate_hit p s _ g
  have a := (stage p s _ (fits s)).mp ⟨_,u,v,g⟩
  have z := Height.four _ _ p s rfl (fits s) h a
  have r := mono s.pc (capacity s) (i:=h+1) (j:=40*capacity s) (by omega)
  unfold tick at *
  omega

theorem quadratic :
    (Stream.encode.data (program p s)).length≤
      52*(40*capacity s+2825761*(capacity s*capacity s))+1 := by
  let b := capacity s
  have e : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) (fits s).1
  have k := total s.pc b (40*b-1)
  rw [show Pool.choices 3^(3+1)=2825761 by decide,
    ← Nat.mul_assoc,Nat.mul_comm (b*b) 2825761] at k
  change (Stream.encode.data (prepare p s b (40*b))).length≤52*(40*b+2825761*(b*b))+1
  have y := length s.pc b (40*b-1)
  rw [show 40*b-1+1=40*b by omega] at y
  rw [space,y]
  omega

end Rule30.Two.Column.Path.Four
