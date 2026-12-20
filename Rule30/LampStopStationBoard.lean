import Rule30.LampStopStationWindow
import Rule30.QuickStopFreeSpanBit

/-!
Two ordinary input bits, no timing or interventions. The same two
bits return as separate operands of the stationary gate after
24 trials. Only the pair 11 causes an alarm. The proof allows
any eastern continuation beyond site 398.
-/
namespace Rule30.LampStop.Station.Board
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Map.Ten (Break)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def load (a c : Bool) := 0xdaf6a5a8e ^^^ (if a then 2^38 else 0) ^^^ (if c then 2^28 else 0)
def row (a c : Bool) := seedRow (load a c)

theorem input (a c : Bool) : row a c 39=a ∧ row a c 29=c := by
  refine ⟨((east _ 39) 38 (by decide)).trans ?_,((east _ 29) 28 (by decide)).trans ?_⟩
  all_goals cases a <;> cases c <;> decide

theorem common (a c : Bool) (i : Int) (u : i≠39) (v : i≠29) :
    row a c i=row false false i := by
  unfold row
  by_cases g : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  cases a <;> cases c <;>
    simp only [seedRow,Decade.east,load,if_true,if_false,Nat.testBit_xor,Nat.testBit_two_pow,
      decide_eq_false (show 38≠j by omega),decide_eq_false (show 28≠j by omega)] <;> simp

theorem ready (a c : Bool) : Primed (row a c) := by
  apply init
  cases a <;> cases c <;> decide

private def count : Bool → Bool → Nat
  | false,false => 11
  | false,true => 33
  | true,_ => 8

private def slot : Bool → Bool → Nat
  | false,false => 21
  | false,true => 8
  | true,_ => 22

private theorem checked (a c : Bool) :
    clear (load a c) 24=true ∧ checkContact (load a c) 24 a (!a) c=true ∧
    (35+11*count a c≤398) ∧
    ((a && c)=false → Port.Queue.Safe (load a c) (count a c) (slot a c)) := by
  cases a <;> cases c <;> decide +kernel

variable {x : Row} {a c : Bool}

structure Result (x : Row) (a c : Bool) : Prop where
  waiting : eligible x 24
  contact : Contact (run x) 24 a (!a) c
  clock : run x 296 3=(a && c)
  positive : (a && c)=true → Loop x 23
  negative : (a && c)=false → Port.Queue.Stable x
  vertical : ∀ t,reports x t ↔ (a && c)=true ∧ t=296
  horizontal : ∀ t,Port.Queue.alarm.fires (run x t) ↔ (a && c)=true ∧ t=296

/-- All four combinations pass through the actual gate, with the
earlier latch high needed to produce the terminal A on the 11 run. -/
theorem suffix (h : Primed x) (v : Upper x 398 (load a c)) : Result x a c := by
  obtain ⟨q,r,l,n⟩ := checked a c
  have bits : Upper x (27+11*24) (load a c) := fun i hi => v i (by omega)
  have e := (h.path bits (by decide) q).2.2
  have m := readContact h bits q r
  have eq : (A x 24 && C x 24)=(a && c) := by rw [A,C,m.1,m.2.2.1]
  have clock : run x 296 3=(a && c) := (physical h e (by decide)).1.trans eq
  have yes (d : (a && c)=true) : Loop x 23 := by
    apply loop h _ (by decide)
    refine ⟨?_,e⟩
    exact (ordinary h e (by decide)).2.2.1.trans (eq.trans d)
  have no (d : (a && c)=false) : Port.Queue.Stable x :=
    Port.Queue.quiet h (fun i hi => v i (by omega)) (n d)
  refine ⟨e,m,clock,yes,no,?_,?_⟩
  all_goals
    intro t
    cases d : (a && c) with
    | true =>
      simp only [true_and]
      first | exact (yes d).report.2.1 t | exact (yes d).report.2.2.1 t
    | false =>
      simp only [Bool.false_eq_true,false_and,iff_false]
      first | exact fun g => (Span.silent h).mpr (no d) ⟨t,g⟩
            | exact Port.Queue.Stable.none h (no d) t

theorem actual (a c : Bool) : Result (row a c) a c :=
  suffix (ready a c) (east _ _)

/-- The other three ordinary runs offer the same fixed input site
at least once in every pair of trials, for arbitrarily late pairs. -/
theorem repeated (n : (a && c)=false) (k : Nat) (l : 2≤k) :
    Window (row a c) k ∨ Window (row a c) (k+1) := by
  have h := ready a c
  have g := (Span.quiet_iff h).mp ((Span.silent h).mpr ((actual a c).negative n))
  exact opportunities h (fun j _ => g j) l

end Rule30.LampStop.Station.Board
