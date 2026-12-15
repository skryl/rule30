import Rule30.TwoColumnTransferBound

/-! Effective first-halt simulation for every table with at most
six labels. Larger sizes may use this installer whenever all first
halts in the same class are known to meet the bound. -/
namespace Rule30.Two.Column.Path.Six
open Reach
open Ray (Table State)
variable {m : Nat} (p : Table m) (s : State m)

def program := prepare p s (capacity s) (Transfer.cutoff m (capacity s))
def row := Stream.encode.row (program p s)

theorem six (u : Table 5) (c : State 5) :
    program u c=prepare u c (capacity c) (Transfer.cap (capacity c)) := by
  rw [program,Transfer.concrete]

theorem installed (v : m+1≤6) : row p s=initial p s (capacity s) :=
  (Path.installed _ _ _ _).mpr (Transfer.complete_six _ _ v)

theorem start (v : m+1≤6) : (simulation p).Rel s (row p s) := by
  rw [installed _ _ v];exact realizes p s

theorem correct (v : m+1≤6) :
    Halts (step p) (stopped p) s ↔ detector.eventually (row p s) :=
  (simulation p).correct (start p s v)

theorem single (v : m+1≤6) (i j : Nat) (a : detector.fires (run (row p s) i))
    (g : detector.fires (run (row p s) j)) : i=j := by
  rw [installed _ _ v] at a g
  exact unique p s _ a g

theorem report (v : m+1≤6) (h : Nat) :
    (∃ t, tick s.pc (capacity s) h≤t ∧ t<tick s.pc (capacity s) (h+1) ∧
      detector.fires (run (row p s) t)) ↔ First.atStep p s h := by
  rw [installed _ _ v]
  exact stage p s _ (fits s)

theorem quiet (v : m+1≤6) {t : Nat}
    (l : tick s.pc (capacity s) (Transfer.cutoff m (capacity s))≤t) :
    ¬ detector.fires (run (row p s) t) := by
  intro g
  rw [installed _ _ v] at g
  obtain ⟨h,u,w⟩ := locate_hit p s _ g
  have a := (stage p s _ (fits s)).mp ⟨_,u,w,g⟩
  have z := Transfer.complete_six _ _ v p s rfl (fits s) h a
  have r := mono s.pc (capacity s) (i:=h+1) (j:=Transfer.cutoff m (capacity s)) (by omega)
  unfold tick at *
  omega

theorem quadratic :
    let b := capacity s
    (Stream.encode.data (program p s)).length≤
      52*(Transfer.cutoff m b+Pool.choices m^(m+1)*(b*b))+1 := by
  let b := capacity s
  let d := Transfer.cutoff m b
  have e : 0<d := by
    have e := Nat.mul_pos (show 0<m+1 by omega)
      (show 0<Blind.rangeX m b+(m+1)+1 by omega)
    unfold d Transfer.cutoff Blind.deadline Blind.stages
    omega
  have k := total s.pc b (d-1)
  rw [← Nat.mul_assoc,Nat.mul_comm (b*b) _] at k
  change (Stream.encode.data (prepare p s b d)).length≤52*(d+Pool.choices m^(m+1)*(b*b))+1
  have y := length s.pc b (d-1)
  rw [show d-1+1=d by omega] at y
  rw [space,y]
  omega

end Rule30.Two.Column.Path.Six
