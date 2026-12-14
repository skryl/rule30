import Rule30.DualClock

/-!
Read the same two physical rays four times. First both are clear.
The next write sets the first one. The penultimate write puts a
complemented copy of the second result on the first ray. The two
final results are the commands consumed by the next packet.
-/
namespace Rule30.Twin.Dual
open RingScan Loop

def lane (s : Pair) (j : Nat) := walks (next s) emit (j+1)

theorem values (s : Pair) :
    Pair.mk (lane s 12).x.bit (lane s 32).x.bit=low ∧
    Pair.mk (lane s 12).y.bit (lane s 32).y.bit=⟨!s.b,true⟩ := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem counts {x y : Tape} {i : Nat} {s : Pair}
    (a : track x i=next s) (b : drop x i=hand y) :
    ports x i=zero ∧ ports (passes x 1) i=low ∧ ports (passes x 2) i=⟨!s.b,true⟩ := by
  have e := prefix_put b
  have f (j : Nat) (h : j<40) : track x (i+j+1)=lane s j := by
    rw [Nat.add_assoc]
    exact movement _ _ _ _ _ a (fun _ l => e _ (by omega))
  rw [ports,ports,ports,e _ (by decide),e _ (by decide),marked_bit,marked_bit,
    previous_bit,previous_bit,f _ (by decide),f _ (by decide)]
  exact ⟨by decide,values s⟩

def reading (p : Program) (s : Pair) (h k r : Nat) :=
  ports (atTime (input p s) (sample h (6*k+r))) (address (k+1))

variable (p : Program) (s : Pair) (h k : Nat)

theorem reading_at (r : Nat) :
    reading p s h k r=ports (passes (stage p s k) r) (address (k+1)) := by
  rw [reading,stage,← passes_add,step_at]
  exact read_ports (room h k r) (observed _ _ _)

theorem writes :
    reading p s h k 3=zero ∧
    reading p s h k 4=low ∧
    reading p s h k 5=⟨!(eval p s (k+1)).b,true⟩ ∧
    reading p s h k 6=eval p s (k+1) := by
  obtain ⟨a,b⟩ := (running p s k).middle
  rw [action] at a
  obtain ⟨x,y,z⟩ := counts a b
  rw [reading_at,reading_at,reading_at,reading_at,← later,
    (invariant _ _ _).read,step_at,show (4:Nat)=3+1 by decide,passes_add,
    show (5:Nat)=3+2 by decide,passes_add]
  exact ⟨x,y,z,rfl⟩

end Rule30.Twin.Dual
