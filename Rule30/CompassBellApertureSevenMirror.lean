import Rule30.CompassBellApertureSevenAnchorOrder

/-!
Restart the exact correspondence from a generated frame, at the
current clock phase. The future need not share the original past.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open FeedRail Scan

structure Mirror (s : Row) (L R d : Nat) (x : Line) : Prop where
  apart : 2≤L
  left : Closed (shift L s)
  right : ∀ i : Int,15*R+d<i → s i=wall d i
  data : ∀ i : Nat,bit (x (d+i))=s (↑i-↑L)
  marks : ∀ i : Nat,tag (x i)=label L d i

variable {s : Row} {L R d : Nat} {x : Line}

theorem Link.current (g : Link s L d x) (h : Support s L R) :
    Mirror (run s d) L R d x :=
  ⟨h.apart,h.stable d,h.far d,g.data,g.marks⟩

theorem Mirror.selected (g : Mirror s L R d x) (i : Nat) :
    (tag (lag x 1 i) && tag (x i))=true ↔ i=d+L+1 := by
  rw [Bool.and_eq_true,g.marks,lag]
  split
  · rw [g.marks,label,label,decide_eq_true_eq,decide_eq_true_eq]
    have := g.apart
    omega
  simp [show tag 0=false by rfl,show i≠d+L+1 by omega]

theorem Mirror.isolated (g : Mirror s L R d x) (i : Nat) :
    (tag (lag x 1 (d+1+i)) &&
      !(tag (lag x 2 (d+1+i)) || tag (x (d+1+i))))=true ↔ i=0 := by
  have := g.apart
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,g.marks,lag,
    if_pos (show 1≤d+1+i by omega)]
  split
  · simp only [g.marks,label,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simp [g.marks,label,show tag 0=false by rfl]
  omega

theorem Mirror.next (g : Mirror s L R d x) :
    Mirror (step s) L R (d+1) (produceBy scheme (Edge.phase d) x) := by
  refine ⟨g.apart,?_,?_,?_,?_⟩
  · change Closed (shift L (run s 1))
    rw [←moved];exact g.left.next
  · intro i u
    rw [step,g.right _ (by omega),g.right _ (by omega),g.right _ (by omega),behind]
  · intro i
    have a : bit (lag x 1 (d+1+i))=s (↑i-↑L) := by
      rw [lag,if_pos (by omega),show d+1+i-1=d+i by omega,g.data]
    have b : bit (x (d+1+i))=s (↑i-↑L+1) := by
      rw [show d+1+i=d+(i+1) by omega,g.data,show (↑(i+1:Nat)-↑L:Int)=↑i-↑L+1 by omega]
    rw [produceBy,cell,(Scan.read _ _).1,a,b,step]
    congr 1
    cases i with
    | zero =>
      rw [if_pos ((g.isolated _).mpr rfl)]
      have z := g.left 1
      rw [shift,show -↑(1:Nat)-(L:Int)=0-↑L-1 by omega] at z
      exact z.symm
    | succ i =>
      rw [if_neg (mt (g.isolated _).mp (by omega)),lag,if_pos (by omega),
        show d+1+(i+1)-2=d+i by omega,g.data]
      congr 1;omega
  intro i
  rw [produceBy,cell,(Scan.read _ _).2,lag]
  split
  · rw [g.marks,label,label];congr 1;apply propext;omega
  rw [show tag 0=false by rfl,label,decide_eq_false (by omega)]

theorem Mirror.test (g : Mirror s L R d x) (i : Nat) :
    Scan.probe scheme (Edge.phase d) x i=true ↔ i=d+L+1 ∧ alarm.fires s := by
  change detect (Edge.phase d) (lag x 2 i) (lag x 1 i) (x i)=true ↔ _
  rw [detect,Bool.and_eq_true,Bool.and_eq_true,g.selected i,Bool.not_eq_true',Watched.alarm_iff]
  by_cases e : i=d+L+1
  · subst i
    rw [lag,if_pos (by omega),Nat.add_sub_cancel,g.data,
      show d+L+1=d+(L+1) by omega,g.data,
      show (↑L-↑L:Int)=0 by omega,show (↑(L+1:Nat)-↑L:Int)=1 by omega]
    simp
  simp [e]

theorem Mirror.appended (g : Mirror s L R (d+1) x) :
    ∀ i<scheme.extra,x (width L R d+i)=scheme.fill (Edge.phase d) i := by
  intro i _
  let j := width L R d+i-(d+1)
  have u : width L R d+i=d+1+j := by unfold j width;omega
  have a := g.data j
  have b := g.marks (d+1+j)
  rw [label,decide_eq_false (by unfold j width;omega)] at b
  rw [g.right _ (by unfold j width;omega),wall] at a
  have v : (↑j-↑L:Int)%15=i%15 := by unfold j width;omega
  rw [v] at a
  rw [u,show x (d+1+j)=binary (bit (x (d+1+j))) (tag (x (d+1+j))) by
    exact (show ∀ y : Digit,y=binary (bit y) (tag y) by decide) _,a,b]
  change _=fill (Edge.phase d) i
  rw [fill,wall,show ((Edge.phase d).val+1)%7=(d+1)%7 by unfold Edge.phase;dsimp;omega]

end Rule30.Watched.Control.Seven.Edge.Anchor
