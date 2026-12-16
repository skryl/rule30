import Rule30.CouplerDartGap
import Rule30.CopperDartPlan

/-! Use the enabled branch's geometry for all four inputs. Each row is
installed by exact rewind. The labels on the two physical pins are valid
on every branch, including the branch that ignores its second argument. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

variable (s : Socket) (a b : Bool)

def target := s.takeoff true b a
def seed := Edge.rewind (target s a b) (s.bound-s.base true) s.time

theorem above (i : Int) (l : s.upper true<i) :
    target s a b i=s.board true true i := by
  have p : 0<s.base true+i := by unfold Dart.Socket.upper at l;omega
  rw [target,Dart.Socket.takeoff,Dart.put,if_neg (by omega),
    Dart.Socket.board,Dart.Socket.board,Copper.place,Copper.place,
    Dart.same _ _ _ _ (by omega),Dart.same _ _ _ _ (by omega)]

theorem bounded (i : Int) (l : s.bound-s.base true<i) : target s a b i=false := by
  rw [above _ _ _ _ (by unfold Dart.Socket.upper;have := s.pos;omega)]
  exact s.bounded true true i l

theorem installed : run (seed s a b) s.time=target s a b :=
  (Edge.restored (bounded s a b) s.time).1

theorem support (i : Int) (l : s.bound-s.base true-↑s.time<i) : seed s a b i=false :=
  (Edge.restored (bounded s a b) s.time).2 0 (Nat.zero_le _) i (by omega)

theorem pins :
    target s a b (s.upper true)=a ∧ target s a b (s.lower true)=(!b) := by
  have z := s.pins true b
  rw [s.installed] at z
  rw [target,Dart.Socket.takeoff,Dart.put,Dart.put,if_pos rfl,
    if_neg (by unfold Dart.Socket.lower;have:=s.positive true;omega)]
  exact ⟨rfl,z.2⟩

theorem unchanged : target s true b=s.board true b := by
  rw [target,s.departureAt,Dart.ordinary];rfl

theorem sameExceptHead (u : Bool) (i : Int) (l : i≠s.upper true) :
    target s a b i=target s u b i := by
  simp only [target,Dart.Socket.takeoff,Dart.put,if_neg l]

theorem first : Rightmost (frame (target s a b) s.c.period)
    (target s a b) (s.upper true) :=
  GuardMeet.transfer (s.both true true).1 (above s a b)

theorem second (e : s.g a=s.g true) :
    Rightmost (frame (target s a b) (s.c.period+s.c.period)) (target s a b) (s.lower true) := by
  have e₁ : s.base a=s.base true := by rw [Dart.Socket.base,Dart.Socket.base,e]
  have e₂ : s.upper a=s.upper true := by rw [Dart.Socket.upper,Dart.Socket.upper,e₁]
  have e₃ : s.lower a=s.lower true := by rw [Dart.Socket.lower,Dart.Socket.lower,e₂,e]
  rw [←e₃]
  apply GuardMeet.transfer (s.both a b).2
  intro i l
  have w : 0-↑(distance s.c a)<s.base true+i := by
    rw [Dart.Socket.lower,Dart.Socket.upper,e₁] at l
    exact (show 0-↑(s.g a)<s.base true+i by omega)
  have j : 0-↑(distance s.c true)<s.base true+i := by
    unfold Dart.Socket.g at e
    omega
  rw [target,s.departureAt,Dart.Socket.board,Copper.place,Copper.place,e₁,
      Dart.launch,Dart.put,Dart.same _ _ _ _ j,Dart.same _ _ _ _ w,lane,lane]
  split <;> split <;> first | omega | rfl

theorem near (t : s.c.period%2=0) (h : s.g true≤2) :
    Rightmost (frame (target s a b) (s.c.period+s.c.period)) (target s a b) (s.lower true) :=
  second s a b (commonNear s.c true a t h).symm

theorem mounted :
    Ready (run (seed s a b) (s.contact true)) (41*↑s.links) (s.g true) a b := by
  have e : s.project true b a b=run (seed s a b) (s.contact true) := by
    rw [s.changed,Dart.sameContact,Dart.Socket.contact,run_add,installed,target,s.departureAt]
    funext i
    rw [Copper.translate]
    rfl
  rw [←e]
  exact s.redirect true b a b

end Rule30.Coupler.FixedPair
