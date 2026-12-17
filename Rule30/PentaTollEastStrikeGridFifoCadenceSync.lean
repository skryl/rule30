import Rule30.PentaTollEastStrikeGridFifoCadenceMarks

/-! Acquire the absolute starting tick from a finite recording with
no external clock. If two consecutive double highs begin at offsets
a and b then their absolute dates differ by a factor of two, so the
starting tick is b−2a. A recording may even start inside a mark. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

def pairAt (w : Word) (a : Nat) := play w a && play w (a+1)

def framed (w : Word) (a b : Nat) :=
  decide (a<b ∧ b+1<w.length) && pairAt w a && pairAt w b &&
    ((List.range b).all fun i => decide (i≤a) || !pairAt w i)

def read (w : Word) :=
  (List.range w.length).any fun a =>
    (List.range w.length).any fun b => framed w a b && Archive.late lookup (b-2*a) w

theorem larger (r s : Nat) (h : r≤s) : mark r≤mark s :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem twice (r : Nat) : mark (r+1)=2*mark r := by
  rw [mark,mark,Nat.pow_succ]
  omega

theorem ahead (r : Nat) : r<mark r := by
  have : r<2^r := Nat.lt_two_pow_self
  unfold mark
  omega

variable {x : Row} (h : initial gate x)
include h

theorem inside (cut n i : Nat) (l : i+1<n) :
    pairAt (segment (trace x) cut n) i=true ↔ ∃r,cut+i=mark r := by
  rw [pairAt,Bool.and_eq_true,segment,played _ _ _ (by omega),played _ _ _ l]
  rw [←Nat.add_assoc,double h]

theorem origin (cut n a b : Nat) (f : framed (segment (trace x) cut n) a b=true) :
    b-2*a=cut := by
  simp only [framed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',segmentLength] at f
  obtain ⟨⟨⟨⟨l,u⟩,v⟩,w⟩,z⟩ := f
  obtain ⟨r,e⟩ := (inside h cut n a (by omega)).mp v
  obtain ⟨s,g⟩ := (inside h cut n b u).mp w
  have p : r<s := by
    rcases Nat.lt_or_ge r s with y|y
    · exact y
    have := larger _ _ y
    omega
  have q := larger (r+1) s p
  rw [twice] at q
  rcases Nat.eq_or_lt_of_le q with y|y
  · omega
  let i := mark (r+1)-cut
  have d := twice r
  have := ahead r
  have k : i<b := by unfold i;omega
  have m : pairAt (segment (trace x) cut n) i=true :=
    (inside h cut n i (by omega)).mpr ⟨r+1,by unfold i;omega⟩
  have := (z i k).resolve_left (by unfold i;omega)
  rw [m] at this
  contradiction

theorem acquired (cut : Nat) :
    ∃a b k,∀n,k≤n → a<n ∧ b<n ∧ framed (segment (trace x) cut n) a b=true := by
  let a := mark cut-cut
  let b := mark (cut+1)-cut
  have g := ahead cut
  have v := twice cut
  have p : cut+a=mark cut := by unfold a;omega
  have q : cut+b=mark (cut+1) := by unfold b;omega
  refine ⟨a,b,b+2,?_⟩
  intro n l
  simp only [framed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',segmentLength]
  refine ⟨by omega,by omega,⟨⟨⟨by omega,by omega⟩,
    (inside h cut n a (by omega)).mpr ⟨cut,p⟩⟩,
    (inside h cut n b (by omega)).mpr ⟨cut+1,q⟩⟩,?_⟩
  intro i c
  rcases (Nat.lt_or_ge a i).symm with e|e
  · exact .inl e
  apply Or.inr
  apply Bool.eq_false_iff.mpr
  intro m
  obtain ⟨r,t⟩ := (inside h cut n i (by omega)).mp m
  rcases (Nat.lt_or_ge cut r).symm with u|u
  · have := larger _ _ u
    omega
  have := larger (cut+1) r u
  omega

omit h

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem sound (cut t : Nat) (b : read (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  simp only [read,List.any_eq_true,Bool.and_eq_true] at b
  obtain ⟨i,_,j,_,e,f⟩ := b
  rw [origin (installed p s) cut t i j e] at f
  obtain ⟨m,g⟩ := Archive.witness (archive p s) cut t f
  exact Reader.sound p s m g

theorem persistent (cut : Nat) (z : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → read (segment (recording p s) cut t)=true := by
  obtain ⟨m,g⟩ := Reader.persistent p s z
  obtain ⟨u,d⟩ := Archive.eventually (archive p s) cut (g m (Nat.le_refl _))
  obtain ⟨i,j,v,e⟩ := acquired (installed p s) cut
  refine ⟨u+v,?_⟩
  intro t l
  obtain ⟨a,b,f⟩ := e t (by omega)
  simp only [read,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength]
  exact ⟨i,a,j,b,f,by rw [origin (installed p s) cut t i j f];exact d t (by omega)⟩

theorem detects (cut : Nat) :
    (∃t,read (segment (recording p s) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,b⟩
    exact sound p s cut t b
  intro z
  obtain ⟨m,b⟩ := persistent p s cut z
  exact ⟨m,b m (Nat.le_refl _)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
