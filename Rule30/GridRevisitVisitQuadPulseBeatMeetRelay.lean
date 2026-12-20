import Rule30.GridRevisitVisitQuadPulseBeatMeetLane

/-!
Both the ordinary AND result and a diagnostic one-cell replacement control a clean launch. The western continuation at the launch may be any tape and is identical in all branches.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Twin.Stage

def next (s : Tape) := Repeat.unscan after.reverse s
def receiver (s : Tape) := Rec.concat word.testBit 126 (Repeat.unscan pilot.reverse (next s))
def layout (b : Bool) (s : Tape) := Rec.concat (Toggle.word b).testBit 31 (receiver s)

structure Ready (x : Tape) (n : Nat) (s : Tape) (b z : Bool) : Prop where
  low : x (n+28)=true
  near : x (n+29)=b
  gate : x (n+30)=z
  strip : Window x (n+31) 126 (phase b).testBit
  tail : drop x (n+157)=next s

variable {x s : Tape} {n : Nat} {a b z : Bool}

theorem prepare (hn : 2≤n) (f : Future x n (trigger a)) (d : drop x n=layout b s) :
    Ready (steps x 40) n s b (a && b) := by
  obtain ⟨w,r⟩ := Stage.unpack d
  obtain ⟨u,g⟩ := Stage.unpack r
  have l : (trigger a).length=26 := by cases a <;> rfl
  have h := gate b a
  rw [past_irrelevant (by omega : 4≤(trigger a).length) _ _ _ (trace x n 4)] at h
  have c := examine_ok (l:=29) hn w rfl f h
  have e := pilot_ok b
  have k : (past b).length=40 := by cases b <;> rfl
  rw [past_irrelevant (by omega : 4≤(past b).length) _ _ _ (trace x (n+31) 4)] at e
  have p := examine_ok (l:=124) (by omega) u rfl c e
  have y : trace (steps x 40) (n+157) 40=pilot.reverse := p
  have t : trace (steps x 40) (n+31) 40=(past b).reverse := by
    rw [Future,k] at c
    exact c
  have q : ∀j,j<31 → drop x n j=(Toggle.word b).testBit j := w
  obtain ⟨r₁,r₂,r₃⟩ := rawGate a b
  refine ⟨(knownWidth f q (by omega : (trigger a).length≤40) _ (by omega) (by decide)).trans r₁,
    (knownWidth f q (by omega : (trigger a).length≤40) _ (by omega) (by decide)).trans r₂,
    (knownWidth f q (by omega : (trigger a).length≤40) _ (by omega) (by decide)).trans r₃,?_,?_⟩
  · intro i li
    change drop (steps x 40) (n+31) i=_
    rw [Repeat.before,t,phase,←Repeat.many_ok]
    exact fillLocalMany (x:=drop x (n+31)) (y:=word.testBit) u _ _ li
  rw [Repeat.before,y,g,Repeat.packed]

theorem Ready.set (h : Ready x n s b z) (v : Bool) :
    Ready (RingScan.replace x (n+30) v) n s b v := by
  refine ⟨(if_neg (by omega : n+28≠n+30)).trans h.low,
    (if_neg (by omega : n+29≠n+30)).trans h.near,if_pos rfl,?_,?_⟩
  · exact fun i l => (if_neg (by omega : n+31+i≠n+30)).trans (h.strip i l)
  funext i
  exact (if_neg (by omega : n+157+i≠n+30)).trans (congrFun h.tail i)

theorem Ready.sends (h : Ready x n s b z) : Future x (n+157) (later z) := by
  have u : state (push x) (n+31)=triple b z := by
    rw [show n+31=n+29+2 by omega,Growth.decode,h.near,h.gate]
  have a : push x (n+29)=(!b) := by
    rw [show n+29=n+27+2 by omega,push,h.near,h.low];simp
  have v : state (push (push x)) (n+31)=triple (!b) (!z) := by
    rw [show n+31=n+29+2 by omega,Growth.decode,a,show n+29+1=n+28+2 by omega,
      push,h.gate,h.low];simp
  have g := Twin.move h.strip
  rw [u] at g
  have j := Twin.move g
  rw [v] at j
  obtain ⟨f,q,w⟩ := free_okay b z
  rw [show later z=hot::warm::(later z).drop 2 by rfl]
  exact future_cons.mpr ⟨(Twin.emit h.strip).trans f,
    future_cons.mpr ⟨(Twin.emit g).trans q,free_ok (Range.inside j) w⟩⟩

structure Arrived (x : Tape) (n : Nat) (s : Tape) (z : Bool) : Prop where
  value : x (n+156)=z
  phase : state (push x) (n+157)=triple true z
  tail : drop x (n+157)=s
  more : Future x (n+157) (finish z)

theorem Ready.receive (h : Ready x n s b z) : Arrived (steps x 64) n s z := by
  obtain ⟨e,g⟩ := Live.split (u:=after.reverse) (a:=finish z)
    (by rw [List.reverse_reverse];exact h.sends)
  have p : trace (steps x 64) (n+157) 64=after.reverse := e
  have q : state (push (steps x 64)) (n+157)=triple true z := (future_cons.mp g).1
  have f : (state (push (steps x 64)) (n+157)).bit=steps x 64 (n+156) :=
    congrFun (RingScan.recover _) (n+156)
  rw [q] at f
  refine ⟨f.symm.trans (by cases z <;> rfl),q,?_,g⟩
  rw [Repeat.before,p,h.tail,next,Repeat.packed]

theorem receive (hn : 2≤n) (f : Future x n (trigger a)) (d : drop x n=layout b s) :
    Arrived (steps x 104) n s (a && b) := by
  rw [show 104=40+64 by rfl,steps_add]
  exact (prepare hn f d).receive

theorem trial (hn : 2≤n) (f : Future x n (trigger a)) (d : drop x n=layout b s) (v : Bool) :
    let y := RingScan.replace (steps x 40) (n+30) v
    Arrived (steps y 64) n s v := ((prepare hn f d).set v).receive

open Twin.Stage.Race

theorem Arrived.launch (h : Arrived x n (Socket.stock .direct s) z) :
    Primed (steps x 4) (n+174) Pick.pulse 0 (Turn.lead z) ∧
    drop (steps x 4) (n+174)=s := by
  have g := Socket.launch (n:=n+155) h.tail
  change Primed (steps x 4) (n+174) Pick.pulse 0 (Turn.lead (x (n+156))) ∧
    drop (steps x 4) (n+174)=s at g
  rwa [h.value] at g

theorem launch (hn : 2≤n) (f : Future x n (trigger a))
    (d : drop x n=layout b (Socket.stock .direct s)) :
    Primed (steps x 108) (n+174) Pick.pulse 0 (Turn.lead (a && b)) ∧
    drop (steps x 108) (n+174)=s := by
  rw [show 108=104+4 by rfl,steps_add]
  exact (receive hn f d).launch

theorem forceLaunch (hn : 2≤n) (f : Future x n (trigger a))
    (d : drop x n=layout b (Socket.stock .direct s)) (v : Bool) :
    let y := RingScan.replace (steps x 40) (n+30) v
    Primed (steps y 68) (n+174) Pick.pulse 0 (Turn.lead v) ∧
    drop (steps y 68) (n+174)=s := by
  dsimp only
  rw [show 68=64+4 by rfl,steps_add]
  exact (trial hn f d v).launch

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
