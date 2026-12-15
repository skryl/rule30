import Rule30.TwoFeedbackGate

/-!
At each launch the two unary amounts are X and the high part h of
Y. The third register is one physical bit b, giving Y=h+b. Each
nonterminal launch removes one unary symbol from every nonempty
amount. The live branch writes the next b. A terminal symbol keeps
both unary words self delimiting even on coincident exhaustion.
-/
namespace Rule30.Two.Feedback
open Packet Routing.Op Recurrent Recurrent.Line

def finish : Nat → Row
  | 0 => control (true,true) ground
  | h+1 => control (false,false) (finish h)

def tape : Nat → Nat → Row
  | 0,h => finish h
  | x+1,h => control (code (decide (h=0))) (tape x (h-1))

def Ready (r : Row) (x h : Nat) (b : Bool) := At r (tape x h) (packet b)

def rounds (r : Row) (n : Nat) := frame r (40*n)

theorem rounds_zero (r : Row) : rounds r 0=r := frame_zero _

theorem rounds_succ (r : Row) (n : Nat) :
    rounds r (n+1)=rounds (frame r 40) n := by
  rw [rounds,rounds,show 40*(n+1)=40+40*n by omega,frame_add]

theorem rounds_phys (r : Row) (n : Nat) (i : Int) :
    rounds r n i=run r (520*n) (i-240*↑n) := by
  rw [rounds,frame,show 13*(40*n)=520*n by omega,
    show 6*↑(40*n:Nat)=240*(n:Int) by omega]

variable {x h : Nat} {b : Bool} {r : Row}

private theorem head_cmd (a : LeftEq r (tape x h)) :
    ∃ u : Row, ∃ q : Instruction,
      LeftEq r (control q u) ∧ q.1=decide (h=0) ∧
      (opcode q).testBit 18=decide (x≠0) ∧
      (0<x+h → u=tape (x-1) (h-1)) := by
  cases x with
  | zero =>
    cases h with
    | zero => exact ⟨ground,(true,true),a,rfl,rfl,by omega⟩
    | succ h => exact ⟨finish h,(false,false),a,rfl,rfl,fun _ => rfl⟩
  | succ x =>
    refine ⟨tape x (h-1),code (decide (h=0)),a,rfl,?_,fun _ => rfl⟩
    rw [decide_eq_true (show x+1≠0 by omega)]
    cases decide (h=0) <;> rfl

theorem unary (a : LeftEq r (tape x h)) :
    r (-1)=decide (x≠0) ∧ r (-13)=decide (h=0) := by
  obtain ⟨u,q,v,l,d,_⟩ := head_cmd a
  have f : Has r (-19) 19 (opcode q) := (readied (op_safe q) v).1
  have k : (opcode q).testBit 6=q.1 := by
    rcases q with ⟨p,s⟩
    cases p <;> cases s <;> decide
  exact ⟨(f 18 (by decide)).symm.trans d,(f 6 (by decide)).symm.trans (k.trans l)⟩

theorem read_next (a : LeftEq r (tape x h)) (l : 0<x+h) :
    LeftEq (frame r 40) (tape (x-1) (h-1)) := by
  obtain ⟨u,q,v,_,_,d⟩ := head_cmd a
  have f : LeftEq (frame r 1) (Line.clock 39 u) := by
    intro i p
    have e := (readied (op_safe q) v).2 i p
    change run r 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e
  have g := clock_read f
  rw [← frame_add,d l] at g
  exact g

/-- Two independent unary tracks at the same addresses on every
visit, including past the first X-zero for reading residual h. -/
theorem tracks (a : LeftEq r (tape x h)) (n : Nat) (l : n≤max x h) :
    rounds r n (-1)=decide (n<x) ∧ rounds r n (-13)=decide (h≤n) := by
  induction n generalizing r x h with
  | zero =>
    rw [rounds_zero,(unary a).1,(unary a).2]
    simp [Nat.pos_iff_ne_zero]
  | succ n ih =>
    rw [rounds_succ]
    obtain ⟨u,v⟩ := ih (read_next a (by omega)) (by omega)
    rw [u,v]
    constructor <;> exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then 1+count (fun i => f (i+1)) n else 0

private theorem counted {f : Nat → Bool} {k : Nat} (n : Nat) (e : k≤n)
    (a : ∀ i≤k, f i=decide (i<k)) : count f n=k := by
  induction n generalizing f k with
  | zero => rw [count];omega
  | succ n ih =>
    rw [count,a _ (by omega)]
    cases k with
    | zero => rfl
    | succ k =>
      rw [if_pos (decide_eq_true (by omega)),ih (k:=k) (by omega) (by
        intro i l
        rw [a _ (by omega)]
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega))]
      omega

def amounts (r : Row) (n : Nat) :=
  (count (fun i => rounds r i (-1)) n,count (fun i => !rounds r i (-13)) n)

theorem amounts_eq (a : LeftEq r (tape x h)) (n : Nat) (l : max x h≤n) :
    amounts r n=(x,h) := by
  refine Prod.ext (counted _ (by omega) (fun i li => (tracks a i (by omega)).1)) ?_
  refine counted n (by omega) ?_
  intro i li
  rw [(tracks a i (by omega)).2]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Ready.test (a : Ready r x h b) :
    r (-1)=decide (x≠0) ∧ r (-13)=decide (h=0) ∧ r 82=b ∧
    run r 1 0=decide (x=0) := by
  obtain ⟨i,j⟩ := unary a.base
  have u : (word (packet b)).testBit 82=b ∧ (word (packet b)).testBit 1=true := by
    cases b <;> decide
  have e : r 1=true := (a.data 1 (by decide)).symm.trans u.2
  refine ⟨i,j,(a.data 82 (by decide)).symm.trans u.1,?_⟩
  change (r (-1) ^^ (r 0 || r 1))=_
  rw [i,e,Bool.or_true]
  by_cases l : x=0 <;> simp [l]

theorem Ready.setup (a : Ready r (x+1) h b) :
    Setup r (tape x (h-1)) (code (decide (h=0))) (!b) := a

end Rule30.Two.Feedback
