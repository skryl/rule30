import Rule30.TwoFeedbackSwitchInput

/-!
Either raw sample can be changed on any one lap. In the low region
this runs the rest of the same machine from the complementary label
and complementary Y. Above it, the current top word repairs the
perturbation before the next visit.
-/
namespace Rule30.Two.Feedback.Control.Switch
open Wall (detector)
open Recurrent (toggle)

def press (u : Row) (z : Int) (pc : Bool) := toggle (run u (tick pc)) (z+site pc)

theorem remote (r : Row) (w : Word) (d : Nat) (pc : Bool) :
    press (board r w d) (Branch.center w.length d) pc=board (change r pc) w d := by
  funext i
  unfold board Wall.place change press
  rw [toggle,toggle,Recurrent.translate]
  unfold Branch.center distance
  split <;> split <;> first | rfl | omega

theorem edited {r : Row} {w : Word} {l : Level} {d : Nat}
    (a : Live r (0::w) l d) (pc : Bool) (f : low (eval (0::w) (l+2))=false) :
    detector.eventually (press (board r (0::w) d) (Branch.center (0::w).length d) pc) ↔
      eval (0::w) (l+2)=0 := by
  have k : Live (resume r pc) w (l+3) d := ⟨feedback a.ready pc,a.space.next⟩
  have u : eval (0::w) (l+2)=eval w (l+3) := by
    rw [eval,(by decide : ∀ i, act 0 (i+2)=i+3)]
  rw [u] at f ⊢
  have t : run (board (change r pc) (0::w) d) (546-tick pc)=board (resume r pc) w d := by
    funext i
    unfold board Wall.place distance resume
    rw [List.length_cons,Recurrent.translate]
    congr 1
    omega
  rw [remote,← k.eventually f,← t]
  constructor
  · rintro ⟨i,j⟩
    have e : 546-tick pc≤i := by
      apply Nat.le_of_not_gt
      intro z
      refine (a.space.guarded (by simp)).edited a.ready.base (m:=tick pc)
        (by rw [List.length_cons];omega) ?_ j
      intro v h
      exact if_neg (by unfold site;split <;> omega : v≠site pc)
    refine ⟨i-(546-tick pc),?_⟩
    rw [← run_add,show 546-tick pc+(i-(546-tick pc))=i by omega]
    exact j
  rintro ⟨i,j⟩
  exact ⟨546-tick pc+i,by rw [run_add];exact j⟩

variable {Q : Type} (p : Schedule Q)

def other (b : Bool) (y : Nat) := if y≤1 then !b else b
def amount (y : Nat) := if y≤1 then 1-y else y

private theorem regular (q : Q) (b : Bool) (x y : Nat) :
    result p q (y-1) (level y b) x=accepts p q b y x := by
  rw [agrees p q (initial y b).1,(initial y b).2.1,(initial y b).2.2]

theorem alternate (q : Q) (b : Bool) (x y : Nat) :
    result p q (y-1) (level y b+2) x=accepts p q (other b y) (amount y) x := by
  by_cases h : y≤1
  · have v : level y b+2=level (amount y) (other b y) := by
      have e : y=0 ∨ y=1 := by omega
      rcases e with rfl|rfl <;> cases b <;> decide
    rw [v,show y-1=amount y-1 by unfold amount;split <;> omega,regular]
  have g : ∀ i, raise (i+2)=raise i := by decide
  rw [amount,other,if_neg h,if_neg h,← regular]
  cases x with
  | zero => rw [result,result,if_neg (by omega),if_neg (by omega),g]
  | succ x => rw [result,result,send,send,if_neg (by omega),if_neg (by omega),g]

def visit (q : Q) (b : Bool) (y : Nat) : Nat → Word × Q × Bool × Nat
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

private theorem moved (r : Row) (w : Word) (d t : Nat) (i : Int) :
    run (board r w d) t (Branch.center w.length d+i)=run r t i := by
  unfold board Wall.place Branch.center distance
  rw [Recurrent.translate]
  congr 1
  omega

private theorem lower (r : Row) (w : Word) (d : Nat) (i : Int) :
    board r w d (Branch.center w.length d-i)=r (-i) := by
  unfold board Wall.place Branch.center distance
  congr 1
  omega



private theorem higher (r : Row) (w : Word) (d : Nat) (i : Int) :
    board r w d (Branch.center w.length d+i)=r i := moved r w d 0 i

theorem any_test (q : Q) (b : Bool) (x y n : Nat) (h : n≤x) :
    let (u,j,c,v) := visit p q b y n
    let w := words p j (x-n) v
    let d := padding p q x y
    let z := Branch.center w.length d
    let r := run ((encoding p q).row (Feedback.input x y b)) (546*u.length)
    r (z-1598)=decide (n=x) ∧ r (z+77)=c ∧ r (z+80)=decide (v=0) ∧
    run r 11 (z+69)=(!c) ∧ run r 37 (z+57)=decide (v=0) ∧
    ∀ pc, detector.eventually (press r z pc) ↔
      Halts (Two.step (program p)) (stopped (program p)) (source j (other c v) (x-n) (amount v)) := by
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
    rw [(initial v c).2.1] at k z
    rw [(initial v c).2.2] at i o
    dsimp only
    rw [t]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [lower,m];exact Bool.eq_iff_iff.mpr (by simp;omega)
    · rw [higher];exact i
    · rw [higher];exact k
    · exact (moved _ _ _ 11 69).trans o
    · exact (moved _ _ _ 37 57).trans z
    intro pc
    obtain ⟨b₁,b₂,w,hw,_⟩ := head p j (x-n) (v-1)
    change words p j (x-n) v=0::b₁::b₂::w at hw
    have j' : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
    have u' : eval (words p j (x-n) v) (level v c+2)=
        pair false (!accepts p j (other c v) (amount v) (x-n)) := by
      rw [words,output,alternate]
    rw [hw] at s u' ⊢
    rw [edited s pc (by rw [u',(read_bits _ _).1]),u',j',classification]

end Rule30.Two.Feedback.Control.Switch
