import Rule30.BobbinRelayRailTwin
import Rule30.BobbinRelayRailFifteenGrowthBits
import Rule30.BobbinRelayRailFifteenGrowthRange

/-!
A forward trace is in chronological order. Once the given prefix has
run out the checker tries an open edge, falling back to case analysis
on admissible incoming trits when correlations matter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def Future (x : Tape) (n : Nat) (a : Trace) :=
  trace (steps x a.length) n a.length=a.reverse

variable {x : Tape} {n l w : Nat} {q : Carry} {a b u : Trace}

theorem future_cons : Future x n (q::a) ↔
    state (push x) n=q ∧ Future (push x) n a := by
  unfold Future
  rw [List.length_cons,List.reverse_cons,show a.length+1=1+a.length by omega,
    steps_add,show 1+a.length=a.length+1 by omega,join,reverse_cancel]
  change (_ ++ [state (push x) n] = _ ↔ _)
  constructor
  · intro h
    have r := List.append_inj h ((size _ _ _).trans List.length_reverse.symm)
    exact ⟨(List.cons.inj r.2).1,r.1⟩
  · rintro ⟨f,g⟩
    change trace (steps (push x) a.length) n a.length ++ _=_
    rw [f,g]

theorem Future.join (h : Future x n a) (p : Future (steps x a.length) n b) :
    Future x n (a++b) := by
  unfold Future at *
  rw [List.length_append,steps_add,Nat.add_comm a.length b.length,Profile.join,
    reverse_cancel,p,h,List.reverse_append]

theorem move (h : Window x n (l+2) w.testBit) :
    Window (push x) n (l+2) (Repeat.nextBits (state (push x) n) w).testBit := by
  intro i hi
  have p := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at p
  rw [←Repeat.next_ok]
  exact (congrFun p i).trans (fillLocal (x:=drop x n) (y:=w.testBit) h _ i hi)

def readEnd (l w : Nat) := Growth.triple (w.testBit l) (w.testBit (l+1))

theorem emit (h : Window x n (l+2) w.testBit) :
    state (push x) (n+(l+2))=readEnd l w := by
  rw [←Nat.add_assoc,Growth.decode,Nat.add_assoc,h _ (by omega),h _ (by omega)];rfl

def free (l : Nat) : Strip → Trace → Bool
  | _,[] => true
  | s,q::a => Range.exactEnd l s q && free l (Range.advance s) a

theorem free_ok {s : Strip} (h : Range.Inside x n l s) (e : free l s a=true) :
    Future x (n+2+(l+2)) a := by
  induction a generalizing s x with
  | nil => rfl
  | cons q a ih =>
    rw [free,Bool.and_eq_true] at e
    exact future_cons.mpr ⟨h.finished e.1,ih h.step e.2⟩

def examine (l : Nat) : Nat → Trace → Trace → Trace → Bool
  | _,_,_,[] => true
  | w,u,q::t,b::s => readEnd l w == b &&
    examine l (Repeat.nextBits q w) ((q::u).take 4) t s
  | w,u,[],b::s => free l (Range.pack w l) (b::s) ||
    (readEnd l w == b && [cold,warm,hot].all fun q =>
      !legal5 (q::u) || examine l (Repeat.nextBits q w) ((q::u).take 4) [] s)

theorem shift (e : trace x n 4=u) :
    trace (push x) n 4=(state (push x) n :: u).take 4 := by
  subst u
  rw [trace,RingScan.recover]
  rfl

theorem examine_ok (hn : 2≤n) (h : Window x n (l+2) w.testBit)
    (t : trace x n 4=u) (p : Future x n a) (e : examine l w u a b=true) :
    Future x (n+(l+2)) b := by
  induction b generalizing x w u a with
  | nil => rfl
  | cons b s ih =>
    cases a with
    | cons q a =>
      rw [future_cons] at p
      rw [examine,Bool.and_eq_true,beq_iff_eq,←p.1] at e
      exact future_cons.mpr ⟨(emit h).trans e.1,ih (move h) (shift t) p.2 e.2⟩
    | nil =>
      rw [examine,Bool.or_eq_true] at e
      rcases e with g | r
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [Nat.add_comm 2 n] at *
        exact free_ok (Range.inside h) g
      rw [Bool.and_eq_true,beq_iff_eq] at r
      have z := five (push x) n
      rw [show 5=4+1 from rfl,trace,RingScan.recover,t] at z
      have g := List.all_eq_true.mp r.2 (state (push x) n)
        (by cases state (push x) n <;> simp)
      rw [z,Bool.not_true,Bool.false_or] at g
      exact future_cons.mpr ⟨(emit h).trans r.1,ih (move h) (shift t) (a:=[]) rfl g⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
