import Rule30.DoubleRelayBalanceRead

/-!
The two raw counter heads on the same labelled orbit. The physical
signed register continues through either ordering. Its low two
digits are the raw arithmetic output of the live X-controlled gate.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler

def visit (r y i : Nat) := frame (slab (load y) r) (512*i)

theorem whereAt (r y i : Nat) (j : Int) :
    visit r y i j=run (seed r y) (512*i) (j+512*(i:Int)-512*(r:Int)) := by
  rw [seed,Contact.beforePlace,show j+512*(i:Int)-512*(r:Int)+512*(r:Int)-↑(512*i:Nat)=j by omega]
  rfl

theorem live (r y i : Nat) (le : i≤r) : Dock (visit r y i) (remain i y) (r-i) :=
  (setup (loaded y) r).iter i le

theorem heads (r y i : Nat) (a : i≤r) (b : i≤y) :
    Contact.Gap (visit r y i) (Contact.aim (r-i)) ∧
    Front (visit r y i) (edge (y-i)) := by
  have h := live r y i a
  rw [remainOld _ _ b] at h
  refine ⟨h.front,?_,?_⟩
  · intro j hj
    rw [h.input _ (by unfold edge at hj;omega),(head _).west _ hj]
  obtain ⟨q,p⟩ := (head (y-i)).head
  refine ⟨q,?_⟩
  intro j hj
  rw [h.input _ (by unfold edge;omega),p _ hj]

theorem zeroY (r y i : Nat) (a : i≤r) (b : i≤y) :
    y=i ↔ ∀ j< -35, visit r y i j=ink j := by
  have h := live r y i a
  rw [remainOld _ _ b] at h
  constructor
  · intro p j hj
    exact (h.input _ (by omega)).trans (west _ _ (by unfold edge;omega))
  intro e
  by_cases p : y=i
  · exact p
  have u := (heads r y i a b).2.one
  rw [e _ (by unfold edge;omega),ink,decide_eq_false (by unfold edge;omega)] at u
  contradiction

theorem signed (r y i w : Nat) (le : i≤r) :
    (clock.decode id (bits (visit r y i)) w+i)%2^w=y%2^w ∧
    (raw (visit r y i)+y)%4=i%4 := by
  have h := live r y i le
  rw [h.bits,raw,low,Machine.high,h.input _ (by decide),h.input _ (by decide)]
  exact ⟨decode _ _ _,residue _ _⟩

theorem control (r y i : Nat) (le : i≤r) (e : Bool) :
    let v := Contact.revise (visit r y i) e
    let z := decide (i=r) ^^ e
    frame v 2 20=z ∧ (raw (Contact.write v)+y)%4=(i+(!z).toNat)%4 := by
  have g := (live r y i le).command e
  simp only [show r-i=0 ↔ i=r by omega] at g
  dsimp only
  rw [g.2,Nat.mod_add_mod]
  refine ⟨g.1,?_⟩
  have := residue i y
  omega

theorem reuse (r y i : Nat) (le : i<r) :
    low (visit r y (i+1))=low (Contact.write (visit r y i)) ∧
    Machine.high (visit r y (i+1))=Machine.high (Contact.write (visit r y i)) := by
  have h := live r y i (Nat.le_of_lt le)
  rw [show r-i=r-(i+1)+1 by omega] at h
  have q : visit r y (i+1)=frame (visit r y i) 512 := by
    unfold visit
    rw [Nat.mul_succ,Ruler.add]
  rw [q]
  exact h.continue

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
