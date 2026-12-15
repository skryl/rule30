import Rule30.CompassBellApertureSevenAnchor

/-!
Exact alarm correspondence on every supported patch. The source is
one fixed cyclic program. Its initial tape is obtained directly from
the initial physical cells, without a time limit or an output bit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan

def width (L R d : Nat) := L+15*R+16+16*d
def exponent (L R d : Nat) := (width L R 0).log2+1+d
def initialLine (s : Row) (L : Nat) : Line := fun i => binary (s (↑i-↑L)) (label L 0 i)
def frame (L R d : Nat) (x : Line) := board (exponent L R d) (width L R d) (Edge.phase d) x
def input (s : Row) (L R : Nat) := table.encode (frame L R 0 (initialLine s L))
def target := table.target
def begin (s : Row) (L R : Nat) := CTS.initial table.program (input s L R)

theorem growth (L R d : Nat) : width L R (d+1)=width L R d+16 := by
  unfold width;omega

theorem room (L R d : Nat) : width L R d≤2^exponent L R d := by
  induction d with
  | zero => exact Nat.le_of_lt Nat.lt_log2_self
  | succ d ih =>
    rw [growth,show exponent L R (d+1)=exponent L R d+1 by rfl,Nat.pow_succ]
    unfold width at *;omega

variable {s : Row} {L R d : Nat} {x : Line}

theorem Link.appended (g : Link s L (d+1) x) (h : Support s L R) :
    ∀ i<scheme.extra,x (width L R d+i)=scheme.fill (Edge.phase d) i := by
  intro i _
  let j := width L R d+i-(d+1)
  have u : width L R d+i=d+1+j := by unfold j width;omega
  have a := g.data j
  have b := g.marks (d+1+j)
  rw [label,decide_eq_false (by unfold j width;omega)] at b
  rw [h.far _ _ (by unfold j width;omega),wall] at a
  have v : (↑j-↑L:Int)%15=i%15 := by unfold j width;omega
  rw [v] at a
  rw [u,show x (d+1+j)=binary (bit (x (d+1+j))) (tag (x (d+1+j))) by
    exact (show ∀ y : Digit,y=binary (bit y) (tag y) by decide) _,a,b]
  change _=fill (Edge.phase d) i
  rw [fill,wall,show ((Edge.phase d).val+1)%7=(d+1)%7 by unfold Edge.phase;dsimp;omega]

theorem track (h : Support s L R) (d : Nat) (q : ∀ i<d,¬alarm.fires (run s i)) :
    ∃ n x,d≤n ∧ table.Clear (begin s L R) n (table.state 0 (frame L R d x)) ∧ Link s L d x := by
  induction d with
  | zero =>
    refine ⟨0,initialLine s L,Nat.le_refl _,?_,?_,?_⟩
    · rw [begin,input,←table.initial];exact .nil _
    · intro i;rw [Nat.zero_add,initialLine,(Scan.read _ _).1];rfl
    intro i;exact (Scan.read _ _).2
  | succ d ih =>
    obtain ⟨n,x,u,p,g⟩ := ih (fun i l => q i (by omega))
    have z := g.advance h
    have b (i : Nat) (_ : i<width L R d) : Scan.probe scheme (Edge.phase d) x i=false :=
      Bool.eq_false_iff.mpr (fun e => q d (by omega) ((g.test h.apart i).mp e).2)
    obtain ⟨k,v,f⟩ := refreshBy scheme (room L R d) b (z.appended h)
    refine ⟨n+k,_,by omega,?_,z⟩
    rw [frame,Edge.later,growth]
    exact p.add f

theorem marked (h : Support s L R) {d : Nat} (q : ∀ i<d,¬alarm.fires (run s i))
    (u : alarm.fires (run s d)) : Halts CTS.next target.marked (begin s L R) := by
  obtain ⟨_,x,_,p,g⟩ := track h d q
  exact p.push (foundBy scheme (room L R d) (i:=d+L+1) (by unfold width;omega)
    ((g.test h.apart _).mpr ⟨rfl,u⟩))

theorem exact (h : Support s L R) :
    alarm.eventually s ↔ Halts CTS.next target.marked (CTS.initial target.prog (input s L R)) := by
  constructor
  · rintro ⟨d,p⟩
    apply Classical.byContradiction
    intro no
    have quiet (k : Nat) : ¬alarm.fires (run s k) := by
      induction k using Nat.strongRecOn with
      | ind k ih => exact fun e => no (marked h ih e)
    exact quiet d p
  rintro ⟨i,a⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨n,x,l,p,g⟩ := track h (i+1) (fun k _ u => no ⟨k,u⟩)
  exact p.avoid (by omega : i<n) a

end Rule30.Watched.Control.Seven.Edge.Anchor
