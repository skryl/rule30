import Rule30.TwoFeedbackBranchScript

/-!
One pulse may be inverted at any source test, including the last.
The eventual result is exactly halting from the chosen live label
with the same remaining counters. The board is changed at one site
on one tick. Its remaining tape and register are never reloaded.
-/
namespace Rule30.Two.Feedback.Control.Branch
open Wall (detector)
open Boundary (trace send)

private theorem edited {r : Row} {w : Word} {l : Level} {d : Nat}
    (a : Live r w l d) (h : 0<w.length) (c : Bool) (f : low (eval w (set l c))=false) :
    detector.eventually (press (board r w d) (center w.length d) (some c)) ↔
      eval w (set l c)=0 := by
  have b : Live r (w++[]) l d := by simpa
  obtain ⟨s,g,t⟩ := resume_block b h (some c)
  rw [List.append_nil,wait] at t
  have m : detector.eventually (board s [] d) ↔ eval w (set l c)=0 := g.eventually f
  rw [← m,← t]
  constructor
  · rintro ⟨i,j⟩
    have e : 546*w.length-tick c≤i := by
      apply Nat.le_of_not_gt
      intro z
      rw [remote] at j
      refine (a.space.guarded h).edited a.ready.base (m:=tick c) (by omega) ?_ j
      intro k v
      exact if_neg (by unfold site;split <;> omega : k≠site c)
    refine ⟨i-(546*w.length-tick c),?_⟩
    rw [← run_add,show 546*w.length-tick c+(i-(546*w.length-tick c))=i by omega]
    exact j
  rintro ⟨i,j⟩
  exact ⟨546*w.length-tick c+i,by rw [run_add];exact j⟩

variable {Q : Type} (p : Schedule Q)

def visit (q : Q) (b : Bool) (y : Nat) : Nat → Word × Q × Bool × Nat
  | 0 => ([],q,b,y)
  | n+1 =>
    let (u,j,c,v) := visit q b y n
    (u++Boundary.code p j (v-1),p.next j,changePC p j c v,update p j c v)

private theorem next_state (q : Q) (b : Bool) (y : Nat) :
    level (update p q b y) (changePC p q b y)=send p q (y-1) (level y b) ∧
      update p q b y-1=y-1-1 := by
  obtain ⟨h,c,g⟩ := initial y b
  obtain ⟨u,t,z⟩ := step_ok p q h
  rw [g,c] at t z
  rw [t,z]
  exact ⟨(recover u).1,(recover u).2.1⟩

theorem before (q : Q) (b : Bool) (x y n : Nat) (h : n≤x) :
    let (u,j,c,v) := visit p q b y n
    words p q x y=u++words p j (x-n) v ∧ eval u (level y b)=level v c := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have g := ih (by omega)
    rw [visit]
    cases e : visit p q b y n with
    | mk u jv =>
      rcases jv with ⟨j,c,v⟩
      rw [e] at g
      obtain ⟨a,d⟩ := g
      refine ⟨?_,?_⟩
      · change _=(u++Boundary.code p j (v-1))++words _ _ _ _
        rw [a,show x-n=x-(n+1)+1 by omega,words,trace,List.append_assoc,words,
          (next_state p j c v).2]
      change eval (u++Boundary.code p j (v-1)) (level y b)=_
      rw [compose,d,(Boundary.code_ok _ _ _ _).2.2,(next_state p j c v).1]

private theorem moved (r : Row) (w : Word) (d t : Nat) (i : Int) :
    run (board r w d) t (center w.length d+i)=run r t i := by
  unfold board Wall.place center distance
  rw [Recurrent.translate]
  congr 1
  omega

private theorem lower (r : Row) (w : Word) (d : Nat) (i : Int) :
    board r w d (center w.length d-i)=r (-i) := by
  unfold board Wall.place center distance
  congr 1
  omega

theorem any_test (q : Q) (b : Bool) (x y n : Nat) (h : n≤x) :
    let (u,j,c,v) := visit p q b y n
    let w := words p j (x-n) v
    let d := padding p q x y
    let z := center w.length d
    let r := run ((encoding p q).row (Feedback.input x y b)) (546*u.length)
    r (z-1598)=decide (n=x) ∧ r (z-1)=decide (v≤1) ∧ r (z+77)=c ∧
    run r 1 (z+56)=decide (v=0) ∧ run r 2 (z+70)=decide (v=0) ∧
    ∀ k, detector.eventually (press r z (some k)) ↔
      Halts (Two.step (program p)) (stopped (program p)) (source j k (x-n) v) := by
  have a := before p q b x y n h
  cases e : visit p q b y n with
  | mk u jv =>
    rcases jv with ⟨j,c,v⟩
    rw [e] at a
    obtain ⟨a,g⟩ := a
    have f := compiled (words p q x y) (level y b)
    rw [launch,padding,a]
    rw [a] at f
    obtain ⟨s,t⟩ := f.visit
    rw [g] at s
    obtain ⟨m,i,k,o,z⟩ := observations p j (x:=x-n) s (initial v c).1
    rw [(initial v c).2.1] at i o z
    rw [(initial v c).2.2] at k
    dsimp only
    rw [t]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [lower,m];exact Bool.eq_iff_iff.mpr (by simp;omega)
    · rw [lower,i]
    · exact (moved _ _ _ 0 77).trans k
    · exact (moved _ _ _ 1 56).trans o
    · exact (moved _ _ _ 2 70).trans z
    intro j'
    have r := edited s (by unfold words;have := Boundary.length p j (x-n) (v-1);omega) j'
      (by unfold words;rw [Boundary.output,(read_bits _ _).1])
    have b' : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
    have p' := reset (initial v c).1 j'
    conv at r =>
      rhs
      unfold words
      rw [Boundary.output,b',agrees p j p'.1,p'.2.1,p'.2.2,(initial v c).2.1,← classification]
    exact r

end Rule30.Two.Feedback.Control.Branch
