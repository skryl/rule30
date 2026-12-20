import Rule30.BobbinRelayRailTwinStageRaceStride

/-!
A fixed observation clock reads the emitted bit through the count.
Sampling starts after the launch. On one branch the available count
is 2k−j. On the other it is 3j−2k. The latter stays strictly positive.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stride

def waves (k j : Nat) := 4*(j-k)
def spend (k j : Nat) := 133*j-134*k
def rest (u : Bool) (k j : Nat) := if u then 2*k-j else 3*j-2*k
def clock (j : Nat) := 18+1995*j
def edge (j : Nat) := 46+2852*j
def watch (j : Nat) : Int := -28-857*↑j

variable {x : Tape} {k j : Nat}

theorem bounds (pos : 0<k) (ready : 134*k≤133*j)
    {u : Bool} (l : u=false ∨ j≤2*k) :
    spend k j≤Plain.lift u (waves k j) ∧
    Plain.lift u (waves k j)-spend k j=rest u k j ∧
    (spend k j != Plain.lift u (waves k j))=(!u || decide (j<2*k)) := by
  cases u
  · simp only [spend,waves,Plain.lift,Plain.rate,rest,Bool.false_eq_true,if_false,Bool.not_false,
      Bool.true_or,bne_iff_ne]
    omega
  · have lim := l.resolve_left (by decide)
    simp only [spend,waves,Plain.lift,Plain.rate,rest,if_true,Bool.not_true,Bool.false_or]
    refine ⟨by omega,by omega,?_⟩
    by_cases lo : j<2*k
    · rw [decide_eq_true lo];exact bne_iff_ne.mpr (by omega)
    rw [decide_eq_false lo,bne_eq_false_iff_eq]
    omega

theorem live (pos : 0<k) (ready : 134*k≤133*j)
    (h : drop x (ray k+1)=supply 0) (l : x (ray k)=false ∨ j≤2*k) :
    steps x (clock j-time k) (edge j)=(!x (ray k) || decide (j<2*k)) := by
  obtain ⟨p,_,q⟩ := bounds pos ready l
  have f := Plain.read (by unfold ray;omega) h p
  rw [q,show 4+15*spend k j=clock j-time k by unfold spend clock time;omega,
    show ray k+19+713*waves k j=edge j by unfold waves ray edge;omega] at f
  exact f

theorem profile (pos : 0<k) (ready : 134*k<133*j)
    (h : drop x (ray k+1)=supply 0) (l : x (ray k)=false ∨ j≤2*k) :
    Primed (steps x (clock j-time k)) (edge j+1) pulse (15*rest (x (ray k)) k j)
      (Turn.lead (!x (ray k))) := by
  obtain ⟨p,q,_⟩ := bounds pos (by omega) l
  have f := Plain.remaining (by unfold ray;omega) h (by unfold spend;omega) p
  rw [q,show 4+15*spend k j=clock j-time k by unfold spend clock time;omega,
    show ray k+20+713*waves k j=edge j+1 by unfold waves ray edge;omega] at f
  exact f

theorem coordinate (j : Nat) : ↑(clock j)-↑(edge j)=watch j := by
  unfold clock edge watch
  omega

theorem hit (a : State) (w : List Bool) (pos : 0<w.length)
    (ready : 134*w.length≤133*j) (l : bit a w=false ∨ j≤2*w.length) :
    Rule30.run (row (input a w)) (clock j) (watch j)=(!bit a w || decide (j<2*w.length)) := by
  obtain ⟨b,d⟩ := contact a w
  have e := live pos ready d (by rw [b];exact l)
  rw [b,←steps_add,Nat.add_sub_of_le (by unfold time clock;omega),←run_eq] at e
  rw [←coordinate]
  simpa only [atTime,Cascade.frame,Int.zero_add] using e

theorem counter (a : State) (w : List Bool) (pos : 0<w.length)
    (ready : 134*w.length<133*j) (l : bit a w=false ∨ j≤2*w.length) :
    Primed (steps (input a w) (clock j)) (edge j+1) pulse (15*rest (bit a w) w.length j)
      (Turn.lead (!bit a w)) := by
  obtain ⟨b,d⟩ := contact a w
  have e := profile pos ready d (by rw [b];exact l)
  rw [b,←steps_add,Nat.add_sub_of_le (by unfold time clock;omega)] at e
  exact e

end Stride
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
