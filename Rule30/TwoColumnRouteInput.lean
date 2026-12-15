import Rule30.TwoColumnRouteSharp

/-!
The all-ticks simulation and its first-halt intervals on an
explicit finite input for every three-label table.
-/
namespace Rule30.Two.Column.Path.Triple
open Ray (Table State)
open Reach
variable (p : Table 2) (s : State 2)

def program := prepare p s (capacity s) (3*capacity s)
def row := Stream.encode.row (program p s)

theorem prepared :
    row p s=initial p s (capacity s) := by
  have e : 2≤capacity s := by
    rw [capacity,Nat.pow_succ]
    have : 0<2^(max s.x s.y).log2 := Nat.two_pow_pos _
    omega
  exact (installed _ _ _ _).mpr ((Route.sharp _ _ _ (by omega)).mpr (by omega))

theorem start : (simulation p).Rel s (row p s) := by rw [prepared];exact realizes p s

theorem correct : Halts (step p) (stopped p) s ↔ detector.eventually (row p s) :=
  (simulation p).correct (start p s)

theorem single (i j : Nat) (a : detector.fires (run (row p s) i))
    (g : detector.fires (run (row p s) j)) : i=j := by
  rw [prepared] at a g
  exact unique p s _ a g

theorem report (h : Nat) :
    (∃ t, tick s.pc (capacity s) h≤t ∧ t<tick s.pc (capacity s) (h+1) ∧
      detector.fires (run (row p s) t)) ↔ First.atStep p s h := by
  rw [prepared]
  exact stage p s _ (fits s)

theorem quiet {t : Nat} (l : tick s.pc (capacity s) (3*capacity s)≤t) :
    ¬ detector.fires (run (row p s) t) := by
  intro g
  rw [prepared] at g
  obtain ⟨h,u,v⟩ := locate_hit p s _ g
  have a := (stage p s _ (fits s)).mp ⟨_,u,v,g⟩
  have z := (installed p s (capacity s) (3*capacity s)).mp (prepared p s) p s rfl (fits s) h a
  have r := mono s.pc (capacity s) (i:=h+1) (j:=3*capacity s) (by omega)
  unfold tick at *
  omega

theorem quadratic :
    (Stream.encode.data (program p s)).length≤
      52*(3*capacity s+15625*(capacity s*capacity s))+1 := by
  let b := capacity s
  have e : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) (fits s).1
  have k := total s.pc b (3*b-1)
  rw [show Pool.choices 2^(2+1)=15625 by decide,
    ← Nat.mul_assoc,Nat.mul_comm (b*b) 15625] at k
  change (Stream.encode.data (prepare p s b (3*b))).length≤52*(3*b+15625*(b*b))+1
  have y := length s.pc b (3*b-1)
  rw [show 3*b-1+1=3*b by omega] at y
  rw [space,y]
  omega

end Rule30.Two.Column.Path.Triple
