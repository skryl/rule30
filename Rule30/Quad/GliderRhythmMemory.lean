import Rule30.Quad.GliderRhythmAdapter

/-! The memory bit is a literal single-cell input. Before contact
the two guard rays hide the stored bit from the whole remaining
program. At contact that same moving cell contains the exclusive
OR. Its new value, even if replaced in a diagnostic copy, is the
next input to an arbitrary physical continuation. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Ruler
open Courier (Below rewind)

def wait (n : Nat) := 2*(n+1)
def index (j : Int) (n : Nat) := j-2*↑(wait n)
def still (j : Int) : Row := fun i => decide (i=j-1)
def under (j : Int) (n : Nat) (y : Row) := rewind (still j) (bridge j y) (j-2) (wait n)
def memory (j : Int) (n : Nat) (b : Bool) (y : Row) := Courier.set (under j n y) j b

variable {x y : Row} {j : Int} {n : Nat} {q b : Bool}

theorem clearTop (j : Int) (n : Nat) (y : Row) (i : Int) (hi : i≥j-2) :
    under j n y i=still j i := Courier.rewind_high _ _ _ _ _ hi

theorem startGuard (j : Int) (n : Nat) (y : Row) : Guard (under j n y) j false 0 := by
  rw [Guard,clearTop _ _ _ _ (by omega),clearTop _ _ _ _ (by omega)]
  simp [still,show j-2≠j-1 by omega]

theorem stillGuard (j : Int) (n : Nat) (y : Row) (t : Nat) :
    Guard (frame (under j n y) t) j false t := by
  have u (r : Nat) (i : Int) (hi : i≥j) : frame (under j n y) r i=false := by
    induction r generalizing i with
    | zero =>
      rw [origin,clearTop _ _ _ _ (by omega),still,decide_eq_false (by omega)]
    | succ r ih =>
      rw [add,Courier.tick,ih _ hi,ih _ (by omega),ih _ (by omega)]
      rfl
  induction t with
  | zero => rw [origin];exact startGuard _ _ _
  | succ t ih =>
    rw [add]
    exact ih.move (u _ _ (by omega)) (u _ _ (by omega))

theorem bridgeGuard (j : Int) (y : Row) : Guard (bridge j y) j false 0 := by
  rw [Guard,bridge,reserve,Courier.rewind_high _ _ _ _ _ (by omega),
    Courier.rewind_high _ _ _ _ _ (by omega),carton,carton]
  rw [show (j-2-(j-10)).toNat=8 by omega,show (j-1-(j-10)).toNat=9 by omega]
  decide

theorem approach (h : Below x (memory (index j n) n b y) j) (p : Port x j q) :
    Gap x (index j n) (wait n) q b ∧ Guard x (index j n) b 0 ∧
    Below x (under (index j n) n y) (index j n-2) := by
  have pos : 0<wait n := by unfold wait;omega
  have lo : index j n<j := by unfold index;omega
  refine ⟨?_,?_,?_⟩
  · constructor
    · rw [h _ lo,memory,Courier.set,if_pos rfl]
    · intro i lt gt
      rw [show index j n+2*↑(wait n)=j by unfold index;omega] at gt
      rw [h _ gt,memory,Courier.set,if_neg (by omega),clearTop _ _ _ _ (by omega),
        still,decide_eq_false (by omega)]
    · rw [show index j n+2*↑(wait n)=j by unfold index;omega]
      exact p.bit
    rw [show index j n+2*↑(wait n)=j by unfold index;omega]
    exact p.pair.2
  · rw [Guard,h _ (by omega),h _ (by omega),memory,Courier.set,if_neg (by omega),
      Courier.set,if_neg (by omega),clearTop _ _ _ _ (by omega),clearTop _ _ _ _ (by omega)]
    simp [still,show index j n-2≠index j n-1 by omega]
  intro i hi
  rw [h _ (by omega),memory,Courier.set,if_neg (by omega)]

theorem contact (h : Below x (memory (index j n) n b y) j) (p : Port x j q) :
    let z := frame x (wait n)
    let k := index j n
    x k=b ∧ z k=(b ^^ q) ∧ z (k+1)=true ∧ Below z (bridge k y) k := by
  obtain ⟨g,a,u⟩ := approach h p
  have e : wait n=2*n+1+1 := by unfold wait;omega
  rw [e] at g
  let k := index j n
  have pre : Below (frame x (wait n)) (frame (under k n y) (wait n)) (k-2) := by
    apply sameLow u
    intro i hi
    exact (g.protect a i (by omega)).merge (stillGuard k n y i)
  have z : Below (frame x (wait n)) (bridge k y) (k-2) := by
    intro i hi
    exact (pre i hi).trans (Courier.rewind_low _ _ _ _ _ hi)
  have last := g.protect a (wait n) (by omega)
  have r := g.finish
  rw [←e] at r
  have mem : Guard (frame x (wait n)) k false 0 := by
    rw [Guard] at last ⊢
    rw [last.1,last.2,show wait n%2=0 by unfold wait;omega]
    simp
  have on := bridgeGuard k y
  have v := z.next (mem.1.trans on.1.symm)
  rw [show k-2+1=k-1 by omega] at v
  have w := v.next (mem.2.trans on.2.symm)
  rw [show k-1+1=k by omega] at w
  exact ⟨g.bit,r.1,r.2,w⟩

theorem remote (h : Below x (memory (index j n) n b y) j) (p : Port x j q) :
    let z := frame x (wait n+744)
    let k := index j n-999
    Port z k (b ^^ q) ∧ Below z y k := by
  obtain ⟨_,a,c,g⟩ := contact h p
  rw [add]
  exact send g a c

/-- A separate intervention. Only the write itself is replaced.
No preparation changes for different substituted values. -/
theorem change (h : Below x (memory (index j n) n b y) j) (p : Port x j q) (v : Bool) :
    let z := Courier.set (frame x (wait n)) (index j n) v
    let k := index j n-999
    Port (frame z 744) k v ∧ Below (frame z 744) y k := by
  obtain ⟨_,_,c,g⟩ := contact h p
  apply send
  · intro i hi
    rw [Courier.set,if_neg (by omega)]
    exact g _ hi
  · rw [Courier.set,if_pos rfl]
  rw [Courier.set,if_neg (by omega)]
  exact c

end Rule30.Quad.Glider.Rhythm
