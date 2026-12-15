import Rule30.DoubleRelayChoiceGate

/-!
A detector at absolute sites −64 through 72 and a moving reader. Each
iteration takes 1040 ticks and shifts 480 sites to the left. At every
launch the remaining unary heights are separately readable.
-/
namespace Rule30.Two.Choice
open Recurrent Recurrent.Line Feedback.Wall

def distance (n d : Nat) := 80*n+d
def center (n d : Nat) : Int := 6*↑(distance n d)
def board (r : Row) (n d : Nat) := place r (distance n d)
def time (n d : Nat) := 13*distance n d+4

theorem positioned (r : Row) (n d t : Nat) (i : Int) :
    run (board r n d) t (center n d+i)=run r t i := by
  unfold board center place
  rw [translate]
  congr 1
  omega

theorem turn (r : Row) (n d : Nat) :
    run (board r (n+1) d) 1040=board (frame r 80) n d := by
  funext i
  unfold board place frame
  rw [translate]
  congr 1
  unfold distance
  omega

theorem later (n d : Nat) : time (n+1) d=1040+time n d := by
  unfold time distance
  omega

variable {r : Row} {x y n d : Nat} {g : Bool}

theorem Ready.early (a : Ready r n x y g d) {t : Nat} (h : t≤1040*n) :
    ¬detector.fires (run (board r n d) t) := by
  have e := Feedback.Pad.silent (r:=r) (qs:=words n x y) a.legal.base a.space
    (t:=t) (by rw [size];omega)
  rwa [size,show Feedback.Pad.width (2*n) d=distance n d by
    unfold Feedback.Pad.width distance;omega] at e

theorem Ready.endClock (a : Ready r 0 0 0 g d) (t : Nat) :
    detector.fires (run (board r 0 d) t) ↔ t=time 0 d ∧ g=false := by
  have p : At r (Line.clock d stripe) (signal g) := a.legal
  simp only [board,time,distance,Nat.mul_zero,Nat.zero_add]
  by_cases e : t<13*d
  · exact iff_of_false (aligned p.base e) (by omega)
  have v : run (place r d) (13*d)=frame r d := by
    funext i
    unfold place frame
    rw [translate]
  have q := p.skip
  have u : Recurrent.advance (signal g) d=Feedback.packet g := by
    have := a.phase
    apply Fin.ext
    cases g
    · change (2+d)%8=6
      omega
    · change (6+d)%8=2
      omega
  rw [u] at q
  rw [show t=13*d+(t-13*d) by omega,run_add,v,exact_time q]
  exact and_congr (by omega) Iff.rfl

theorem Ready.alarm (a : Ready r n x y g d) (t : Nat) :
    detector.fires (run (board r n d) t) ↔ t=time n d ∧ accepts x y g := by
  induction n generalizing r x y g t with
  | zero =>
    have eq := a.exactSize
    obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := ⟨by omega,by omega⟩
    rw [a.endClock];simp [accepts]
  | succ n ih =>
    by_cases h : t<1040
    · exact iff_of_false (a.early (by omega)) (by rw [later];omega)
    rw [show t=1040+(t-1040) by omega,run_add,turn,ih a.next,
      accepts_next _ _ _ (by have := a.exactSize;omega),later]
    exact and_congr (by omega) Iff.rfl

theorem Ready.eventually (a : Ready r n x y g d) :
    detector.eventually (board r n d) ↔ accepts x y g := by
  simp only [Detector.eventually,a.alarm,exists_eq_left]

/-- On the common positive part each test switches to the other
instruction. Once one height runs out the empty side is selected. -/
def pointer (x y : Nat) (g : Bool) (k : Nat) :=
  if k≤min x y then g ^^ decide (k%2=1) else decide (y<x)

theorem phase_succ (x y : Nat) (g : Bool) (k : Nat) (h : k<max x y) :
    pointer x y g (k+1)=select (x-k) (y-k) (pointer x y g k) := by
  by_cases p : k<min x y
  · rw [pointer,pointer,if_pos (by omega),if_pos (by omega)]
    have b : decide (x-k≠0)=true := decide_eq_true (by omega)
    have c : decide (y-k=0)=false := decide_eq_false (by omega)
    rw [select,b,c]
    have l : k%2=0 ∨ k%2=1 := by omega
    rcases l with l|l <;> cases g <;>
      simp [l,show (k+1)%2=1-k%2 by omega]
  rw [pointer,if_neg (by omega),select]
  split <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega

theorem Ready.atPass (a : Ready r n x y g d) (k : Nat) (h : k≤n) :
    Ready (frame r (80*k)) (n-k) (x-k) (y-k) (pointer x y g k) d ∧
    run (board r n d) (1040*k)=board (frame r (80*k)) (n-k) d := by
  induction k with
  | zero => simp [pointer,frame_zero,a,run]
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    rw [show n-k=(n-(k+1))+1 by omega] at p q
    rw [phase_succ x y g k (by have := a.exactSize;omega),Nat.mul_succ,frame_add,
      Nat.mul_succ,run_add,q,turn,show x-(k+1)=x-k-1 by omega,
      show y-(k+1)=y-k-1 by omega]
    exact ⟨p.next,rfl⟩

/-- The three raw cells suffice for the two unary flags and PC.
The origin depends only on row geometry and the elapsed pass count. -/
theorem Ready.read (a : Ready r n x y g d) (k : Nat) (h : k≤n) :
    let z := run (board r n d) (1040*k)
    let c := center (n-k) d
    z (c-13)=decide (k<x) ∧ z (c-11)=decide (y≤k) ∧ z (c+74)=pointer x y g k := by
  obtain ⟨p,u⟩ := a.atPass k h
  obtain ⟨b,f,v,_⟩ := p.launch
  dsimp only
  rw [u]
  refine ⟨((positioned (frame r (80*k)) (n-k) d 0 (-13)).trans b).trans ?_,
    ((positioned (frame r (80*k)) (n-k) d 0 (-11)).trans f).trans ?_,(positioned (frame r (80*k)) (n-k) d 0 74).trans v⟩
  all_goals apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

theorem Ready.wires (a : Ready r (n+1) x y g d) :
    let z := board r (n+1) d
    let c := center (n+1) d
    run z 4 (c+72)=g ∧
    run z 524 (c-168)=(if run z 4 (c+72) then z (c-11) else z (c-13)) ∧
    run z 1040 (c-406)=run z 524 (c-168) ∧
    run z 1044 (c-408)=run z 524 (c-168) := by
  have h : run (board r (n+1) d) 524 (center (n+1) d-168)=select x y g := by
    have v := (At.output (a.half false)).2
    rw [Bool.xor_false,stage_false] at v
    change run (frame r 40) 4 72=_ at v
    change run (fun i => run r 520 (i-240)) 4 72=_ at v
    rw [translate,← run_add,show 520+4=524 by decide,show (72:Int)-240= -168 by decide] at v
    rw [show center (n+1) d-168=center (n+1) d+(-168) by omega,positioned];exact v
  have b := (positioned r (n+1) d 4 72).trans a.launch.2.2.2
  dsimp only
  rw [b,h,turn,show 1044=1040+4 by decide,run_add,turn,
    show center (n+1) d-406=center n d+74 by unfold center distance;omega,
    show center (n+1) d-408=center n d+72 by unfold center distance;omega]
  have e := positioned (frame r 80) n d 0 74
  rw [run,run] at e
  refine ⟨rfl,?_,e.trans a.next.launch.2.2.1,?_⟩
  case refine_2 =>
    rw [positioned];exact a.next.launch.2.2.2
  rw [show board r (n+1) d (center (n+1) d-11)=_ from
    (positioned r (n+1) d 0 (-11)).trans a.launch.2.1,
    show board r (n+1) d (center (n+1) d-13)=_ from
    (positioned r (n+1) d 0 (-13)).trans a.launch.1]
  rfl

end Rule30.Two.Choice
