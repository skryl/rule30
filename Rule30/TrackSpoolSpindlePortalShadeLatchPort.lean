import Rule30.TrackSpoolSpindlePortalShadeLatchSum

/-!
Choose the placement of the generated pair. Both layouts occupy
23 more rays and take 16 ticks. The two readings become the actual
control slots of the next command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}

def State.layout (q : State) (swap : Bool) :=
  if swap then State.mk q.hi q.lo else q
def State.word (q : State) := 12+q.lo.toNat+16*q.hi.toNat
def join (q : State) (s : Tape) := Rec.concat q.word.testBit 5 s

def dock (swap : Bool) : Nat := if swap then 0xe8278 else 0xf97c8
def path (swap : Bool) :=
  if swap then digits "0121212122020212" else digits "0121222021212220"
def port (swap : Bool) (s : Tape) := plate (dock swap) 23 (path swap) s

theorem test (q : State) (swap : Bool) :
    examine 21 (dock swap) [] (tag q) (path swap)=true ∧
    read (survey 21 (dock swap) (tag q) 16) 18 5 (q.layout swap).word=true := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> cases swap <;> decide +kernel

theorem together (h : Window x n 5 q.word.testBit) (d : drop x (n+5)=s) :
    drop x n=join q s := by
  funext j
  rw [join,Rec.concat]
  split
  · exact h j (by assumption)
  have f := congrFun d (j-5)
  rw [drop,show n+5+(j-5)=n+j by omega] at f
  exact f

theorem receive {swap : Bool} (l : 2≤n) (h : Future x n (tag q))
    (d : drop x n=port swap s) :
    drop (steps x 16) (n+18)=join (q.layout swap) s := by
  have e : examine 21 (dock swap) (trace x n 4) (tag q) (path swap)=true := by
    rw [←(test q swap).1]
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> cases swap <;> rfl
  exact together (see l (Stage.unpack d).1 h (test q swap).2 (by decide))
    (pass (l:=21) (v':=path swap) l h d e (by cases swap <;> rfl))

def route (swap : Bool) (s : Tape) := sumLoad (port swap s)

theorem enter {swap : Bool} (l : 2≤n) (h : Future x n (signal i (phase false i)))
    (d : drop x n=route swap s) :
    steps x 81 (n+88)=(!(classify i).lo) ∧ steps x 81 (n+89)=(classify i).hi ∧
    drop (steps x 97) (n+108)=join ((classify i).layout swap) s := by
  obtain ⟨r,y,e,g⟩ := contact l (input h) d
  rw [show 97=81+16 by decide,steps_add]
  exact ⟨r,y,receive (by omega) e g⟩

def install (swap : Bool) (s : Tape) := load false (route swap s)

theorem launch {swap : Bool} (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install swap s) :
    steps x 141 (n+177)=(!(classify i).lo) ∧ steps x 141 (n+178)=(classify i).hi ∧
    drop (steps x 157) (n+197)=join ((classify i).layout swap) s := by
  have w := (Stage.unpack d).1
  have p := (split (issue l w h)).2
  have v := (forward l h d).2
  rw [show 141=60+81 by decide,show 157=60+97 by decide,steps_add,steps_add]
  exact enter (by omega) p v

theorem raw (h : drop x n=join q s) : x n=q.lo ∧ x (n+4)=q.hi := by
  have w := (Stage.unpack h).1
  refine ⟨(w 0 (by decide)).trans ?_,(w 4 (by decide)).trans ?_⟩ <;>
    rcases q with ⟨a,b⟩ <;> cases a <;> cases b <;> rfl

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
