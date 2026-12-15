import Rule30.TwoColumnLimit

/-!
A seam of any periodic left encoding of a single row already
provides a uniform bound on the whole class. This remains true
if the encoder has changed the period or its phase.
-/
namespace Rule30.Two.Column.Path
open Ray (Table State)
open Plan.Pinned
variable {m : Nat} {p : Table m} {s : State m} {b : Nat}

theorem alternating :
    ∃ r : Nat, ∀ i : Int, i < -(r:Int) → initial p s b i=decide (i%2=0) := by
  obtain ⟨k,h⟩ := idle_tail s.pc b
  have z : ∀ i, k≤i → (input p s b i).on=false := by
    intro i l
    rw [input,h _ l]
    rfl
  rw [initial,finitely_active _ z]
  exact ⟨4*(bits (wire (input p s b)) (13*k)).length,
    fun i l => Stream.prescribe_left _ _ i (by omega)⟩

theorem previous {e : Encoding} {w : List Bool} (a : e.row w=initial p s b)
    (i : Int) (l : i<e.start w) : initial p s b i=decide (i%2=0) := by
  obtain ⟨r,g⟩ := alternating (p:=p) (s:=s) (b:=b)
  let n := e.left.bits.length*(r+i.toNat+1)
  let j : Int := i-2*(n:Int)
  have v : r+i.toNat+1≤n := Nat.le_mul_of_pos_left _ e.left.positive
  have eq : e.row w i=e.row w j := by
    rw [Encoding.row,Encoding.row,if_pos l,if_pos (by unfold j;omega)]
    have h : (e.start w-j-1).toNat=(e.start w-i-1).toNat+
        e.left.bits.length*(2*(r+i.toNat+1)) := by
      rw [Nat.mul_left_comm e.left.bits.length 2]
      change _=_+2*n
      unfold j
      omega
    simp only [Period.read,h,Nat.add_mul_mod_self_left]
  rw [← a,eq,a,g _ (by unfold j;omega),show j%2=i%2 by unfold j;omega]

def extent (e : Encoding) (w : List Bool) := (-(e.start w)).toNat/2+1

theorem seam {e : Encoding} {w : List Bool} (a : e.row w=initial p s b) :
    complete s.pc b (extent e w) := by
  let n := extent e w
  have v : -2*(n:Int)<e.start w := by unfold n extent;omega
  have h : Alternating (initial p s b) (-2*(n:Int)) := by
    refine ⟨by rw [previous a _ v];apply decide_eq_true;omega,?_⟩
    intro j l
    rw [previous a _ (by omega),previous a _ (by omega),Bool.eq_iff_iff]
    simp
    omega
  have r := spread (pin_of_alternating h) n
  rw [show -2*(n:Int)+2*n=0 by omega] at r
  apply forced_tail p s b
  intro t l
  have y := grows s.pc b n
  have d := r (t-9*n)
  rw [← run_add,Nat.add_sub_of_le (by unfold tick at l;unfold n at *;omega)] at d
  exact d

def decides (p : Table m) (s : State m) (k : Nat) :=
  (List.range k).any fun i => decide
    (p (iterateSource (step p) s i).pc=Instr.halt)

theorem reduce {e : Encoding} {w : List Bool} (a : e.row w=initial p s b)
    (program : Table m) (start : State m) (q : start.pc=s.pc) (c : covers start b) :
    decides program start (extent e w)=true ↔ Halts (step program) (stopped program) start := by
  have h := seam a
  rw [← q] at h
  rw [clock_bound program start b h c,decides,List.any_eq_true]
  simp only [List.mem_range,decide_eq_true_eq,stopped]

end Rule30.Two.Column.Path
