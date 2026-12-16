import Rule30.CyclicScanVoteSource
import Rule30.CyclicScanVoteIntervene

/-! Every literal input 000AB(0d000)*. The two first choices
are western pins. The third input is the actual output of the
unbounded eastern scan. Any one-site change acts through the
same real voter and all-time queue detector. -/
namespace Rule30.CyclicScan.Vote
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

namespace Source

def extract : Word → Word
  | _::d::_::_::_::v => d::extract v
  | _ => []
def parse : Word → List Pins × Bool × Input
  | _::_::_::a::b::v => ([(a,b)],false,Choice.pairs (extract v))
  | _ => ([],false,[])
def code (r : Nat) := Vote.code r parse
def board (r : Nat) (a b : Bool) (w : Word) := (code r).row (input a b w)
def site (r m : Nat) := origin r m [(false,false)]
def lap (r m : Nat) := arrival r m [(false,false)] false
def date (r m : Nat) := 26*lap r m+73
def dataBit (w : Word) := decide (0<w.count true)

variable (r : Nat) (a b : Bool) (w : Word)

theorem unpack : extract (w.flatMap digit)=w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change d::extract (w.flatMap digit)=d::w
    rw [ih]

theorem encoded : board r a b w=seed r [(a,b)] false (Choice.pairs w) := by
  rw [board,code,Vote.encoded,input,parse,unpack]

theorem generated : Gate.survives (Choice.pairs w)=dataBit w := by
  rw [Gate.survives,Choice.pairs.high];rfl

theorem live :
    Ready (run (board r a b w) (Gate.stage w.length)) (east (count r w.length [(a,b)]) [(a,b)])
      (plate (count r w.length [(a,b)]) false [(a,b)]) (dataBit w) := by
  have g := handoff r [(a,b)] false (Choice.pairs w)
  rw [Choice.pairs.length,generated] at g
  rw [encoded];exact g

theorem ports :
    let j := site r w.length
    let s := Gate.stage w.length
    let y := run (board r a b w)
    y s (j-13)=a ∧ y s (j-10)=b ∧ y s j=dataBit w ∧
    y (s+15) (j-15)=majority a b (dataBit w) := by
  have q := live r a b w
  have e := q.arrive.2.2
  have k : site r w.length-15=Choice.portAt (count r w.length [(a,b)]) := by
    change Choice.portAt (count r w.length [(a,b)])+15-15=_
    omega
  dsimp only
  rw [k]
  unfold plate at q
  rw [prepare] at q
  exact ⟨q.read.1,q.read.2.1,q.read.2.2,e⟩

theorem correct :
    (∃ i, Meter.alarm (run (board r a b w)) i) ↔ Stops (start a b w) := by
  rw [encoded,detect,generated,stops]
  exact or_iff_right (by decide : false≠true)

theorem firstDate (i : Nat) :
    CyclicScan.Canal.first (run (board r a b w)) i ↔
      Stops (start a b w) ∧ i=date r w.length := by
  rw [encoded,Vote.first,Choice.pairs.length,generated,stops,
    or_iff_right (by decide : false≠true)]
  rfl

theorem fire (h : Stops (start a b w)) :
    Meter.Released (run (board r a b w)) (lap r w.length) ∧
    Meter.Active (Meter.restore (run (board r a b w)) (lap r w.length)) := by
  have k := live r a b w
  have v := (k.route (room _ _) (far _ _ _)).2.2.1 (.inr ((stops a b w).mp h))
  exact ⟨v.release,v.cancel⟩

theorem quiet (h : ¬Stops (start a b w)) :
    Meter.Active (run (board r a b w)) := by
  have g := live r a b w
  apply (g.route (room _ _) (far _ _ _)).2.2.2
  intro v
  exact h ((stops _ _ _).mpr (v.resolve_left (by decide)))

theorem intervention (q : Pins) (f : Bool) :
    let y := trial (board r a b w) (Gate.stage w.length) (site r w.length) q f
    ((∃ i, Meter.alarm y i) ↔ majority q.1 q.2 f=false) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ majority q.1 q.2 f=false ∧ i=date r w.length) := by
  have v := (live r a b w).verdict (room _ _) (far _ _ _) q f
  simp only [or_iff_right (by decide : false≠true)] at v
  exact v

theorem oneSite :
    let y := run (board r a b w) (Gate.stage w.length)
    let j := site r w.length
    let e := dataBit w
    assign y j (!a,b) e=CyclicBank.edit y (j-13) ∧
    assign y j (a,!b) e=CyclicBank.edit y (j-10) ∧
    assign y j (a,b) (!e)=CyclicBank.edit y j := by
  have h := live r a b w
  unfold plate at h
  rw [prepare] at h
  exact h.single

end Source

end Rule30.CyclicScan.Vote
