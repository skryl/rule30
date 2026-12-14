import Rule30.MarkerCycle

/-!
Independent fixed-size marker slots with uniform spacing. The first
occupied slot causes the reversal. Until that event the positive
carrier keeps its bit and the moving six-site detector is silent.
-/
namespace Rule30.Marker.Track
open RightMemory Marker
open Motion (Tape)

def stride := 232704

def atSlot (n : Nat) := interval*n

def time (n : Nat) := 258560*n

theorem aligned (n : Nat) : interval∣atSlot n := Nat.dvd_mul_right _ _

theorem at_time (n : Nat) : time n=10*atSlot n := by unfold time atSlot interval;omega

theorem head (n : Nat) : Marker.launch (atSlot n)= -5-(stride:Int)*n := by
  unfold Marker.launch atSlot interval stride
  omega

def row (b : Bool) (s : Nat → Bool) : Row := fun i =>
  let r := (-5-i).toNat
  if i≤ -5 ∧ r%stride<23 ∧ s (r/stride)=true then (0x3ec0f4:Nat).testBit (r%stride)
  else seed b i

def First (s : Nat → Bool) (n : Nat) := s n=true ∧ ∀ i<n, s i=false

variable {b : Bool} {s : Nat → Bool} {n : Nat}

theorem ready (b : Bool) : Ready (seed b) 0 b := by
  have e := initialized [b]
  have h : encode.row [b]=seed b := by funext i;exact encoded [b] i
  rw [h] at e
  exact e

theorem First.before (p : First s n) (b : Bool) :
    Same (row b s) (seed b) (Marker.launch (atSlot n)) := by
  intro i hi
  rw [head] at hi
  simp only [row]
  rw [if_neg]
  rintro ⟨lt,_,on⟩
  have d : (-5-i).toNat/stride<n := by unfold stride at *;omega
  rw [p.2 _ d] at on
  contradiction

theorem First.contact (p : First s n) (b : Bool) (v : Tape) :
    Contact (row b s) (atSlot n) b 0 v := by
  refine ⟨⟨seed b,ready b,p.before b⟩,?_⟩
  intro i hi
  rw [head,row]
  have lo : -5-(stride:Int)*↑n-↑i≤ -5 := by unfold stride;omega
  have mod : (-5-(-5-(stride:Int)*↑n-↑i)).toNat%stride=i := by unfold stride;omega
  have index : (-5-(-5-(stride:Int)*↑n-↑i)).toNat/stride=n := by unfold stride;omega
  simp only [mod,index,lo,p.1,hi,show i<23 from hi,and_self,if_true,packed v i hi]

theorem First.catches (p : First s n) (b : Bool) :
    seen (row b s) (time n) ∧
    (∀ t : Nat, t<time n → ¬seen (row b s) t) ∧
    (∀ i : Nat, i≤atSlot n → run (row b s) (10*i+2) (↑i+1)=b) ∧
    ReturnMemory.In (run (row b s) (time n+20)) (↑(atSlot n)-8) (!b) := by
  have c := p.contact b (fun _ => false)
  have mark := c.first_hit (Nat.dvd_trans (by decide : 101∣interval) (aligned n))
  rw [at_time]
  exact ⟨mark.1,mark.2,intact (ready b) (p.before b),(c.short (aligned n)).incoming⟩

theorem no_marks (p : ∀ i, s i=false) (b : Bool) : row b s=seed b := by
  funext i
  simp [row,p]

theorem silent (p : ∀ i, s i=false) (b : Bool) (t : Nat) : ¬seen (row b s) t := by
  rw [no_marks p]
  exact no_contact (ready b) t

theorem detects (s : Nat → Bool) (b : Bool) :
    (∃ t, seen (row b s) t) ↔ ∃ n, s n=true := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro e
    exact silent (fun i => Bool.eq_false_iff.mpr (fun on => e ⟨i,on⟩)) b t h
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k<n, s k=true
    · obtain ⟨k,lt,e⟩ := earlier
      exact ih k lt e
    have p : First s n := ⟨h,fun i hi => Bool.eq_false_iff.mpr (fun on => earlier ⟨i,hi,on⟩)⟩
    exact ⟨time n,(p.catches b).1⟩

theorem independent {u v : Nat → Bool} (b : Bool) (n : Nat)
    (rest : ∀ i, i≠n → u i=v i) (j : Int)
    (outside : Marker.launch (atSlot n)<j ∨ j<Marker.launch (atSlot n)-22) :
    row b u j=row b v j := by
  rw [head] at outside
  by_cases far : j≤ -5 ∧ (-5-j).toNat%stride<23
  · have ne : (-5-j).toNat/stride≠n := by unfold stride at *;omega
    simp only [row,rest _ ne]
  simp only [row]
  rw [if_neg (by exact fun h => far ⟨h.1,h.2.1⟩),if_neg (by exact fun h => far ⟨h.1,h.2.1⟩)]

end Rule30.Marker.Track
