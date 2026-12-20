import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwinLiveLow
import Rule30.BobbinRelayRailTwinLiveHigh
import Rule30.BobbinRelayRailTwinLiveRear
import Rule30.BobbinRelayRailTwinSample

/-!
The same 1648 rays advance two front markers by different amounts.
The rear gain is exactly eleven in both cases. One raw bit changes
which front arrives first. A single prescheduled cell distinguishes
the outcomes without interpreting any inverse scans.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

theorem advance {x : Tape} {n i j : Nat} {b : Bool} (hn : 2≤n)
    (f : Ready x n pulse (15*i) (marker b)) (r : At x n (Short.line j))
    (w : Window x n 1648 record) :
    Ahead x (n+1648) (i+75+b.toNat) ∧ At x (n+1648) (Short.line (j+11)) := by
  refine ⟨?_,rear r w⟩
  cases b
  · exact Low.active hn f w
  · exact High.active hn f w

def stock (s : Tape) := Rec.concat record 1648 s
def rowIn (b : Bool) (s : Tape) := seed b (stock s)
def atStart (b : Bool) (s : Tape) := frame b (stock s)

theorem equalCounts (b : Bool) (s : Tape) :
    Ahead (atStart b s) 80 0 ∧ At (atStart b s) 80 (Short.line 1) := by
  have h := setup b (stock s)
  refine ⟨⟨rfl,?_⟩,(prepared b (stock s)).1⟩
  cases b <;> exact (future_cons.mp h.mark).1

theorem result (b : Bool) (s : Tape) :
    Ahead (atStart b s) 1728 (75+b.toNat) ∧
    At (atStart b s) 1728 (Short.line 12) ∧ drop (atStart b s) 1728=s := by
  obtain ⟨r,_,e⟩ := prepared b (stock s)
  have w : Window (atStart b s) 80 1648 record := fun k l => (congrFun e k).trans (if_pos l)
  have v := advance (n:=80) (i:=0) (by decide) (setup b (stock s)) r w
  refine ⟨v.1,v.2,?_⟩
  change drop (frame b (stock s)) (80+1648)=s
  rw [Rec.split,e,stock,Rec.tail]

theorem oneCell (b v : Bool) (s : Tape) :
    replace (rowIn b s) 46 (!v)=rowIn v s := changed _ _ _

theorem direct (b : Bool) (s : Tape) :
    Rule30.run (row (rowIn b s)) 1154 (-573)=b := by
  have h : atTime (atStart b s) (15*75) 1727=(75 != 75+b.toNat) :=
    forward_sample (result b s).1 (by omega)
  change atTime (rowIn b s) (29+15*75) 1727=b
  rw [run_eq,steps_add,←run_eq]
  exact h.trans (by cases b <;> rfl)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
