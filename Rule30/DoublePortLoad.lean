import Rule30.DoublePortDepth
import Rule30.DoublePortReach

/-!
Independent inputs at every finite precision. A controller and one
permanent record support any number of subsequent 64-tick commands.
The two amounts are supplied independently. Masks are recovered from
the physical record. The origin follows the right-moving port.
-/
namespace Rule30.Double.Depth
open Ruler
open Mask (Table)

theorem residue_step (m : Table) (k : Nat) (s : State) :
    residue k (Mask.step m (residue k s))=residue k (Mask.step m s) := by
  have d : (2:Int) ∣ ↑(4*2^k:Nat) := by
    refine ⟨↑(2*2^k:Nat),?_⟩
    omega
  simp only [residue,Mask.step,State.next,State.p,Int.emod_emod_of_dvd _ d,
    Int.emod_sub_emod]

theorem residue_congr (m : Table) {k : Nat} {s r : State}
    (e : residue k s=residue k r) (n : Nat) :
    residue k (Mask.atTime m s n)=residue k (Mask.atTime m r n) := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Int.natCast_succ,Mask.atTime_succ,Mask.atTime_succ,
      ← residue_step m k (Mask.atTime m s n),ih,residue_step]

def load (m : Table) (k : Nat) (s : State) :=
  frame (seed m (initialC m k s)) (64*age m k s)

theorem forever (m : Table) (k : Nat) (s : State) (n : Nat) :
    decode (frame (load m k s) (64*n)) k=(m,residue k (Mask.atTime m s n)) := by
  rw [load,← add,← Nat.mul_add,recover m (range m k s).1,Int.natCast_add,
    ← Mask.atTime_add,residue_congr m (coordinates m k s) n]

theorem now (m : Table) (k : Nat) (s : State) :
    decode (load m k s) k=(m,residue k s) := by
  simpa [origin] using forever m k s 0

theorem load_unique {m v : Table} {k : Nat} {s r : State}
    (h : load m k s=load v k r) : m=v ∧ residue k s=residue k r := by
  have e := now m k s
  rw [h,now] at e
  exact Prod.mk.inj e.symm

private theorem blank (x : Row) (t : Nat) (j : Int)
    (h : ∀ i, j≤i → i≤j+2*t → x i=false) : frame x t j=false := by
  induction t generalizing j with
  | zero => rw [origin];exact h _ (by omega) (by omega)
  | succ t ih =>
    rw [add,Rotor.tick,ih _ (by intros;apply h <;> omega),
      ih _ (by intros;apply h <;> omega),ih _ (by intros;apply h <;> omega)]
    rfl

def radius (k : Nat) := budget (18+k)+8192*2^k

theorem support (m : Table) (k : Nat) (s : State) :
    (∀ j< -(↑(radius k):Int), load m k s j=false) ∧
    (∀ j>(29:Int), load m k s j=false) := by
  obtain ⟨a,b⟩ := range m k s
  obtain ⟨lo,hi⟩ := bounded m a
  constructor
  · intro j l
    apply blank
    intro i _ u
    exact lo i (by unfold radius at l;omega)
  intro j l
  apply blank
  intro i u _
  exact hi i (by omega)

end Rule30.Double.Depth
