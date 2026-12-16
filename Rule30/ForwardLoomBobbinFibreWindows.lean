import Rule30.ForwardLoomBobbinFibre

/-! When the output leads the input, the next digit is forced.
Nineteen finite leads suffice before equality or a passive tail.
The two passive alphabets handle arbitrarily long leads. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Fibre

def leads : List (Point × Tape) := [
  ((1,2),[0]),((1,2),[4]),((1,3),[0,1]),((1,3),[1,0]),((1,4),[0]),
  ((1,4),[1]),((2,1),[1]),((2,1),[3,4]),((3,1),[4]),((3,1),[1,3]),
  ((3,1),[3,1]),((4,1),[1]),((4,1),[3]),((2,2),[0,2]),((2,2),[2,3]),
  ((2,3),[3]),((2,4),[2]),((3,0),[3]),((4,2),[3])]

def ahead (b : Bool) (p : Point) (v : Tape) : Bool :=
  p != target b && (v.isEmpty || leads.contains (p,v) ||
    (p == target (!b) && v.all (letters (!b))))

def behind (b : Bool) (p : Point) (v : Tape) : Bool :=
  p != target b || !(v.all (letters b))

def advance (b : Bool) : Point × Tape → Bool
  | (_,[]) => false
  | (p,r::v) => ahead b (step p r) (v++emit p r)

/-- Test every occurrence of the consumed digit in its emitted word.
The input can lead by just the prefix preceding that occurrence. -/
def cover (b : Bool) (p : Point) (r : Digit) (d : Tape) : Tape → Bool
  | [] => true
  | a::v => (!(a==r && behind b p d) || ahead b (step p r) v) &&
            cover b p r (d++[a]) v

set_option maxHeartbeats 6000000

theorem finite (b : Bool) : leads.all (advance b)=true := by cases b <;> decide +kernel

theorem checked (b : Bool) (p : Point) (r : Digit) :
    cover b p r [] (emit p r)=true := by
  rcases p with ⟨i,j⟩
  cases b <;> decide +revert +kernel

variable {b : Bool} {p : Point} {r : Digit} {d u v w : Tape}

theorem different (h : ahead b p v=true) : p≠target b := by
  rw [ahead,Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.1

theorem crosses (s : cover b p r u (d++r::v)=true)
    (h : behind b p (u++d)=true) : ahead b (step p r) v=true := by
  induction d generalizing u with
  | nil =>
    rw [List.append_nil] at h
    simp [cover,h] at s
    exact s.1
  | cons a d ih =>
    rw [List.cons_append,cover,Bool.and_eq_true] at s
    exact ih s.2 (by rw [List.append_assoc];exact h)

theorem center (s : emit p r=d++r::v) (h : behind b p d=true) :
    ahead b (step p r) v=true := by
  have u := checked b p r
  rw [s] at u
  exact crosses u h

theorem continueLead (h : ahead b p (r::v)=true) :
    ahead b (step p r) (v++emit p r)=true := by
  simp only [ahead,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_cons,
    Bool.false_eq_true,false_or,List.contains_iff,List.all_cons,beq_iff_eq] at h
  rcases h.2 with s|⟨e,l,a⟩
  · exact (List.all_eq_true.mp (finite b)) _ s
  subst p
  obtain ⟨e,t⟩ := passive (!b) r l
  rw [e,ahead,List.all_append,t,a,h.1]
  simp

end Rule30.ForwardLoom.Bobbin.Fifo.Fibre
