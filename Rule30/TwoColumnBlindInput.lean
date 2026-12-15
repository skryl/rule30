import Rule30.TwoColumnBlindFive

/-! Effective first-halt simulation for every table with at most
five labels. Larger sizes may use this installer whenever all first
halts in the same class are known to meet the bound. -/
namespace Rule30.Two.Column.Path.Small
open Reach
open Ray (Table State)
variable {m : Nat} (p : Table m) (s : State m)

def program := prepare p s (capacity s) (Blind.deadline m (capacity s))
def row := Stream.encode.row (program p s)

theorem five (u : Table 4) (c : State 4) :
    program u c=prepare u c (capacity c) (Blind.cap (capacity c)) := by
  rw [program,Blind.calculated]

theorem installed (v : m+1≤5) : row p s=initial p s (capacity s) :=
  (Path.installed _ _ _ _).mpr (Blind.cutoff _ _ v)

theorem start (v : m+1≤5) : (simulation p).Rel s (row p s) := by
  rw [installed _ _ v];exact realizes p s

theorem correct (v : m+1≤5) :
    Halts (step p) (stopped p) s ↔ detector.eventually (row p s) :=
  (simulation p).correct (start p s v)

theorem single (v : m+1≤5) (i j : Nat) (a : detector.fires (run (row p s) i))
    (g : detector.fires (run (row p s) j)) : i=j := by
  rw [installed _ _ v] at a g
  exact unique p s _ a g

theorem report (v : m+1≤5) (h : Nat) :
    (∃ t, tick s.pc (capacity s) h≤t ∧ t<tick s.pc (capacity s) (h+1) ∧
      detector.fires (run (row p s) t)) ↔ First.atStep p s h := by
  rw [installed _ _ v]
  exact stage p s _ (fits s)

theorem quiet (v : m+1≤5) {t : Nat}
    (l : tick s.pc (capacity s) (Blind.deadline m (capacity s))≤t) :
    ¬ detector.fires (run (row p s) t) := by
  intro g
  rw [installed _ _ v] at g
  obtain ⟨h,u,w⟩ := locate_hit p s _ g
  have a := (stage p s _ (fits s)).mp ⟨_,u,w,g⟩
  have z := Blind.cutoff _ _ v p s rfl (fits s) h a
  have r := mono s.pc (capacity s) (i:=h+1) (j:=Blind.deadline m (capacity s)) (by omega)
  unfold tick at *
  omega

theorem quadratic :
    let b := capacity s
    (Stream.encode.data (program p s)).length≤
      52*(Blind.deadline m b+Pool.choices m^(m+1)*(b*b))+1 := by
  let b := capacity s
  let d := Blind.deadline m b
  have e : 0<d := by
    have e := Nat.mul_pos (show 0<m+1 by omega)
      (show 0<Blind.rangeX m b+(m+1)+1 by omega)
    unfold d Blind.deadline Blind.stages
    omega
  have k := total s.pc b (d-1)
  rw [← Nat.mul_assoc,Nat.mul_comm (b*b) _] at k
  change (Stream.encode.data (prepare p s b d)).length≤52*(d+Pool.choices m^(m+1)*(b*b))+1
  have y := length s.pc b (d-1)
  rw [show d-1+1=d by omega] at y
  rw [space,y]
  omega

end Rule30.Two.Column.Path.Small
