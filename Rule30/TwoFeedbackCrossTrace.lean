import Rule30.TwoFeedbackCrossInput

/-!
One pulse may be inverted at any source test, including the last.
The eventual result is exactly halting from the chosen live label
with the same remaining counters. The board is changed at one site
on one tick. Its remaining tape and register are never reloaded.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Wall (detector)
open Branch (level initial recover legal value center press)

variable {Q : Type} (p : Course Q)

def visit (q : Q) (b : Bool) (y : Nat) : Nat → Program × Q × Bool × Nat
  | 0 => ([],q,b,y)
  | n+1 =>
    let (u,j,c,v) := visit q b y n
    (u++code p j (v-1),p.next j,changePC p j c v,update p j c v)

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
      · change _=(u++code p j (v-1))++words _ _ _ _
        rw [a,show x-n=x-(n+1)+1 by omega,words,trace,List.append_assoc,words,
          (next_state p j c v).2]
      change eval (u++code p j (v-1)) (level y b)=_
      rw [compose,d,(code_ok _ _ _ _).2.2,(next_state p j c v).1]

private theorem moved (r : Row) (w : Program) (d t : Nat) (i : Int) :
    run (board r w d) t (center (cost w) d+i)=run r t i := by
  unfold board Wall.place center distance
  rw [Recurrent.translate]
  congr 1
  omega

private theorem lower (r : Row) (w : Program) (d : Nat) (i : Int) :
    board r w d (center (cost w) d-i)=r (-i) := by
  unfold board Wall.place center distance
  congr 1
  omega

theorem any_test (q : Q) (b : Bool) (x y n : Nat) (h : n≤x) :
    let (u,j,c,v) := visit p q b y n
    let w := words p j (x-n) v
    let d := padding p q x y
    let z := center (cost w) d
    let r := run ((encoding p q).row (Feedback.input x y b)) (546*(cost u))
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
    obtain ⟨m,i,k,o,z⟩ := readings p (q:=j) (x:=x-n) s (initial v c).1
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
    obtain ⟨i,j₁,k₁,w,hw,_⟩ := front p j (x-n) (v-1)
    change words p j (x-n) v=letter i::letter j₁::letter k₁::w at hw
    have z : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
    have p' := Branch.reset (initial v c).1 j'
    have e' : eval (words p j (x-n) v) (Branch.set (level v c) j')=
      pair false (!accepts p j j' v (x-n)) := by
      rw [words,output _ _ _ p'.1,p'.2.1,p'.2.2,(initial v c).2.1]
    rw [hw] at s e' ⊢
    rw [s.edited j' (by rw [e',(read_bits _ _).1]),e',z,classification]

end Rule30.Two.Feedback.Control.Cross
