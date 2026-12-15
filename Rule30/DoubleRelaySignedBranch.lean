import Rule30.DoubleRelaySignedBank

/-!
A DECJZ underflow bit can choose either of two arbitrary signed
operations. All nine choices share a seven-tick clock, with the
same data layout after either branch. Reversing just the raw decision
switches branches without spoiling that layout.
-/
namespace Rule30.Two.SignedRelay
open Routing Routing.Op Packet

structure Branch where
  zero : Move
  nonzero : Move
  deriving Repr, DecidableEq

def Branch.choose (r : Branch) (v : Bool) := if v then r.zero else r.nonzero
def Move.index : Move → Nat
  | .down => 0
  | .stay => 1
  | .up => 2

def Branch.word (r : Branch) :=
  [169,552,19,69,1495,339,51,360,1043][3*r.zero.index+r.nonzero.index]!

def Branch.op (r : Branch) : Op := ⟨7,12,r.word,6⟩
def route (x : Row) : Row := fun i => run x 7 (i-5)
def change (x : Row) := Recurrent.toggle x 1
def sense (q : Bool) := if q then Move.down else Move.stay

theorem Branch.safe (r : Branch) : r.op.Safe := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> constructor <;> decide +kernel

private theorem forward (r : Branch) (v : Bool) :
    ∀ b : Fin (2^r.op.reach),
      r.op.gate 6 (sense v).code (r.choose v).code b.val=true := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide +revert +kernel

private theorem backward (r : Branch) (v : Bool) :
    ∀ b : Fin (2^r.op.reach),
      r.op.gate 6 ((sense v).code ^^^ (1 <<< 1)) (r.choose (!v)).code b.val=true := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide +revert +kernel

private theorem aligned (r : Branch) (x : Row) : r.op.turn x=route x := by
  funext i
  change run x 7 (i+7-12)=run x 7 (i-5)
  congr 1;omega

variable {x y : Row} {r : Branch} {v : Bool} {m : Move}

theorem branch (h : LeftEq x (r.op.load y)) (s : Signal x (sense v)) :
    x 1=v ∧ change x 1=(!v) ∧
    (LeftEq (route x) y ∧ Signal (route x) (r.choose v)) ∧
    (LeftEq (route (change x)) y ∧ Signal (route (change x)) (r.choose (!v))) := by
  have g : LeftEq (change x) (r.op.load y) := by
    intro i hi;rw [change,Recurrent.toggle,if_neg (by omega),h _ hi]
  obtain ⟨p,b⟩ := readied r.safe h
  obtain ⟨z,t⟩ := readied r.safe g
  have a := act r.safe p (show Has x 0 6 (sense v).code from s) (forward r v)
  have f : Has (change x) 0 6 ((sense v).code ^^^ (1 <<< 1)) := Recurrent.changed s 1
  have c := act r.safe z f (backward r v)
  rw [aligned] at a b c t
  have d : x 1=v := s.test.trans (by cases v <;> rfl)
  exact ⟨d,by rw [change,Recurrent.toggle,if_pos rfl,d],⟨b,a⟩,t,c⟩

def release : Op := ⟨2,3,6,2⟩
def report (x : Row) : Row := fun i => run x 2 (i-1)

theorem releaseSafe : release.Safe := by constructor <;> decide +kernel

private theorem releaseTest (m : Move) :
    (evolve (Plan.Packed.join 1 3 6 m.code) 2).testBit 0=decide (m=.down) := by
  cases m <;> rfl

theorem finish (h : LeftEq x (release.load y)) (s : Signal x m) :
    LeftEq (report x) y ∧ report x 0=x 1 := by
  obtain ⟨a,b⟩ := readied releaseSafe h
  have g : release.turn x=report x := by
    funext i
    change run x 2 (i+2-3)=run x 2 (i-1)
    congr 1;omega
  rw [g] at b
  have c : Has x (-3) 3 6 := a
  have f := (c.append s).after (m:=1) 2 (by decide)
  exact ⟨b,(f 0 (by decide)).symm.trans ((releaseTest m).trans s.test.symm)⟩

def layout (r : Branch) (a k b l : Nat) (y : Row) :=
  bank a k (r.op.load (bank b l y))

theorem dispatch {a k b l : Nat}
    (h : LeftEq x (layout r a k b l y)) (s : Signal x .down) (fa : a<2^k) :
    let z := visit x k
    amount read x k=a ∧ output x k=a-1 ∧ z 1=decide (a=0) ∧
    Armed (route z) b l y (r.choose (decide (a=0))) ∧
    Armed (route (change z)) b l y (r.choose (!decide (a=0))) := by
  have v : Armed x a k (r.op.load (bank b l y)) .down := ⟨h,s⟩
  obtain ⟨n,u,_,p,t⟩ := v.natural fa (by simp)
  have f : Move.down.out a k=sense (decide (a=0)) := by
    by_cases e : a=0 <;> simp [Move.out,sense,e]
  rw [f] at t
  obtain ⟨w,_,o,e⟩ := branch p t
  exact ⟨n,by simpa [Move.action,Move.plus,Move.minus] using u,w,o,e⟩

end Rule30.Two.SignedRelay
