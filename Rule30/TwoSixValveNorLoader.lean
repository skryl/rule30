import Rule30.TwoSixValveNorKey

/-!
The two unary length fields are read at physical site −3 and
specify the whole fixed launch schedule. No label, instruction
or register contents are decoded by the observer.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)
variable {m d k l n : Nat} {x : Row}

def Header (x : Row) (m d : Nat) :=
  ∀ i, i<skip m d → Rule30.run x i (-3)=decide (i=m+1 ∨ i=m+2+d)

theorem Header.unique (g : Header x m d) (h : Header x k l) : m=k ∧ d=l := by
  have e : m=k := by
    by_cases a : m<k
    · have r := (g (m+1) (by unfold skip;omega)).symm.trans (h _ (by unfold skip;omega))
      rw [decide_eq_true (by omega),decide_eq_false (by omega)] at r
      contradiction
    by_cases b : k<m
    · have r := (h (k+1) (by unfold skip;omega)).symm.trans (g _ (by unfold skip;omega))
      rw [decide_eq_true (by omega),decide_eq_false (by omega)] at r
      contradiction
    omega
  refine ⟨e,?_⟩
  by_cases a : d<l
  · have r := (g (m+2+d) (by unfold skip;omega)).symm.trans (h _ (by unfold skip;omega))
    rw [decide_eq_true (by omega),decide_eq_false (by omega)] at r
    contradiction
  by_cases b : l<d
  · have r := (h (k+2+l) (by unfold skip;omega)).symm.trans (g _ (by unfold skip;omega))
    rw [decide_eq_true (by omega),decide_eq_false (by omega)] at r
    contradiction
  omega

theorem header (p : Table m) (e : Entry m) :
    Header (Loader.encoder.row (key p e)) m e.2.length := by
  intro i l
  have h : i<(key p e).length := by rw [length,total];omega
  rw [Loader.physical,Loader.emitted _ _ h,←head p e l,Rail.tape,List.getElem?_eq_getElem h]
  rfl

def input (p : Table m) (c : Ray.State m) := key p (Finite.initial c)

theorem input_size (p : Table m) (c : Ray.State m) :
    (Loader.encoder.data (input p c)).length=17+total m (c.x+c.y+1) := by
  rw [Loader.size,input,length,Finite.initial,Six.width]

def Launch (s : Board) (w : List Bool) (m d n b : Nat) :=
  ∃ u a, Track.Load s w (total m d) u ∧
    Layer.Run s (blank m d) (prime m) u.now a ∧ Run s m d a n b

def At (x : Row) (m d n b : Nat) :=
  Header x m d ∧ Launch ⟨x,16+total m d⟩ (Loader.incoming x (total m d)) m d n b

theorem at_key (p : Table m) (e : Entry m) (n b : Nat) :
    At (Loader.encoder.row (key p e)) m e.2.length n b ↔
    Launch (Loader.seed (key p e)) (key p e) m e.2.length n b := by
  let w := key p e
  have eq : Loader.incoming (Loader.encoder.row w) (total m e.2.length)=w := by
    rw [Loader.physical,←length p e]
    exact Loader.whole w
  have u : (⟨Loader.encoder.row w,16+total m e.2.length⟩ : Board)=Loader.seed w := by
    rw [Loader.physical,←length p e]
    rfl
  rw [At,and_iff_right (header p e),eq,u]

end Rule30.Two.Six.Valve.Nor.Register
