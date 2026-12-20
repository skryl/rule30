import Rule30.GridRevisitPhaseForkWakeSubtractRound
import Rule30.LampStopBorrowTripleChain

/-!
Any finite body of scalar and three-stage instructions compiles
to one finite header and one staggered interface. Repetition never
requires computing any operand-dependent command during initialization.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
open LampStop.Borrow.Triple
open LampStop.Borrow.Triple.Chain
open Diagonal (Digit)
set_option maxHeartbeats 2400000

theorem pull_append (s r : List Digit) (d : Digit) :
    pull (s++r) d=pull s (pull r d) := by simp [pull]

theorem advance_append (s r : List Digit) (d : Digit) :
    advance d (s++r)=advance d s++advance (push d s) r := by
  induction s generalizing d with
  | nil => rfl
  | cons h s ih => rw [List.cons_append,advance,advance,ih];rfl

theorem compose (s r v : List Digit) : route s (route r v)=route (s++r) v := by
  induction v generalizing s r with
  | nil => rfl
  | cons d v ih =>
    rw [route,route,route,pull_append,advance_append,pull_push,ih]

theorem route_append (s u v : List Digit) :
    route s (u++v)=route s u++route (process s (route s u)) v := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih =>
    rw [List.cons_append,route,route,process,ih];rfl

theorem process_length (s u : List Digit) : (process s u).length=s.length := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih => rw [process,ih,Stock.advance_length]

def layer : Job → Stock
  | .scalar a => ⟨a.code,[]⟩
  | .word s m w => ⟨s.code++program w++m.suffix,m.pad⟩

def Stock.emit (s : Stock) (v : List Digit) := s.body++route s.lanes v
def Stock.link (s r : Stock) : Stock :=
  ⟨s.emit r.body,process s.lanes (route s.lanes r.body)++r.lanes⟩
def plan : List Job → Stock
  | [] => ⟨[],[]⟩
  | a::u => (layer a).link (plan u)

theorem none (v : List Digit) : route [] v=v := by
  induction v with
  | nil => rfl
  | cons d v ih => rw [route];simp only [advance,ih];rfl

theorem layer_emit (a : Job) (v : List Digit) : (layer a).emit v=a.emit v := by
  cases a with
  | scalar b => rw [layer,Stock.emit,none];rfl
  | word s m w => simp [layer,Stock.emit,Job.emit,Mode.code,Mode.more]

theorem layer_time (a : Job) : a.ticks=a.cost+(layer a).lanes.length ∧
    a.shift=2*↑(layer a).lanes.length := by
  cases a with
  | scalar b => exact ⟨rfl,by rfl⟩
  | word s m w =>
    simp only [Job.ticks,Mode.time,Mode.delay,Job.cost,layer,Job.shift,Mode.distance,
      List.length_append,show stop.length=5 by rfl]
    exact ⟨by omega,trivial⟩

theorem encode (u : List Job) (v : List Digit) : (plan u).emit v=code u v := by
  induction u with
  | nil => exact none v
  | cons a u ih =>
    rw [code,←ih,←layer_emit,plan]
    simp only [Stock.emit,Stock.link,route_append,compose,List.append_assoc]

theorem size (u : List Job) : (plan u).body.length=width u := by
  have z := Chain.size u []
  rw [←encode,Stock.emit,List.length_append,route_length] at z
  exact z

theorem timing (u : List Job) :
    ticks u=width u+(plan u).lanes.length ∧ drift u=2*↑(plan u).lanes.length := by
  induction u with
  | nil => exact ⟨rfl,by rfl⟩
  | cons a u ih =>
    obtain ⟨h,k⟩ := layer_time a
    simp only [ticks,width,drift,List.map_cons,List.sum_cons,plan,Stock.link,
      List.length_append,process_length] at ih ⊢
    constructor <;> omega

theorem supply (u : List Job) (l : 0<width u) (n : Nat) :
    pack (plan u).stream (width u+n)=code u (pack (plan u).stream n) := by
  rw [←encode,Stock.emit,←size]
  exact (plan u).supplied (by rwa [size]) n

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
