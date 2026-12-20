import Rule30.HiddenFollowRotorCellCheck

/-!
D and A are distinct raw cells. Assigning D at its read time controls
A 109 ticks later. A separate assignment of A overrides the eventual
report regardless of D or the idle encoding. The stationary receiver
is protected during every flight.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Cell
open HiddenTile
open HiddenTile.Relay (put)
open Fir (view)
open Ruler (frame)
open TagRelay.Sixteen
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Gate (Ready station rail atGate date start)

def Dark (x : Row) (t : Nat) := ∀k,k<t → ∀d, ¬Mark (run x k) station d

def launch (k : Nat) : Int := -1194+↑(start k)
def sample (k : Nat) := start k+265
def port (k : Nat) : Int := -1194+↑(sample k)

abbrev Entry (x : Row) (k : Nat) (d : Bool) := Ready x (launch k) 2080 56 (seed d)
abbrev Source (x : Row) (k : Nat) (d : Bool) := Ready x (port k) 1736 321 (loaded d)
abbrev Target (x : Row) (k : Nat) (d u : Bool) := Ready x (rail k) (room d u) 430 (written d u)
def change (x : Row) (k : Nat) (u : Bool) := put x (port k+1666) u
def send (x : Row) (k : Nat) (a : Bool) := put x (rail k+1539) a

variable {x : Row} {j : Int} {n p q t k : Nat} {d u a : Bool}

theorem dark {i : Int} (s : Tap.Supply x j p) (l : i+16<j) :
    ¬Mark x i d := by
  let r := (j-i).toNat
  exact Path.dark (s r) l (by rw [length];unfold r;omega) d

theorem proceed {v m w : Nat} (h : Ready x j n p q) (c : clear t p q=true)
    (r : Ending.check m w t n q 0xffffffffffffffff v=true) :
    (∀i,i<t → Border (frame x i) j (p+i)) ∧ Strip (frame x t) j m w := by
  have e : Packet.Has (view x j) 0 n q := by
    intro i l
    rw [view,Int.zero_add]
    exact (h.1 i l).symm
  obtain ⟨g,z⟩ := (Ending.begin e).advance r
  rw [Tap.plane] at g
  constructor
  · intro i l
    refine ⟨Packet.evolve q i,?_,cleared c l⟩
    intro b f
    have a := z i l b f
    rw [Tap.plane] at a
    exact a
  intro i l
  have a := g i l
  rw [Int.zero_add] at a
  exact a.symm

theorem travel {v m w : Nat} (h : Ready x j n p q) (l : station+16<j)
    (c : clear t p q=true)
    (r : Ending.check m w t n q 0xffffffffffffffff v=true) :
    Dark x t ∧ Ready (run x t) (j+↑t) m (p+t) w := by
  have a := proceed h c r
  refine ⟨?_,Ready.physical ⟨a.2,h.2.wait a.1 rfl⟩⟩
  intro i f b
  have e := h.2.wait (t:=i) (q:=p+i) (fun z v => a.1 z (by omega)) rfl
  exact dark (d:=b) (fun n => Gate.translate (e n)) (by omega)

theorem reach (h : Entry x k d) : Dark x 265 ∧ Source (run x 265) k d := by
  have z := travel h (by unfold station launch;omega) (previous d).2.1 (previous d).2.2
  rw [show launch k+↑(265:Nat)=port k by unfold launch port sample;omega] at z
  exact z

theorem read (h : Source x k d) : x (port k+1666)=d :=
  (h.1 1666 (by decide)).trans (previous d).1

theorem update (h : Source x k d) (u : Bool) :
    Dark (change x k u) 109 ∧ Target (run (change x k u) 109) k d u := by
  have z := travel (h.edit 1666 u) (by unfold station port;omega)
    (moved d u).2.1 (moved d u).2.2
  rw [show port k+↑(109:Nat)=rail k by unfold port sample rail atGate;omega] at z
  exact z

theorem raw (h : Target x k d u) : x (rail k+1539)=(!u) :=
  (h.1 1539 (by cases d <;> cases u <;> decide)).trans (moved d u).1

theorem output (h : Target x k d u) (a : Bool) :
    Path.Report (send x k a) station (date k-atGate k) (!a) := by
  have z := h.edit 1539 a
  obtain ⟨e,r⟩ := proceed z (carried d u a).1 (carried d u a).2
  have b : Bridge.Arrival (send x k a) (rail k) 430 (Gate.state a) (delay a) :=
    ⟨e,r,by cases a <;> decide⟩
  have c : Cold (send x k a) (rail k) 430 (Gate.route (Gate.blocks k)++[true]) := by
    rw [Gate.route,←List.replicate_succ']
    exact z.2 _
  have w := Gate.rails (Gate.blocks k) a
  have v : delay a + elapsed (Gate.state a) (Gate.route (Gate.blocks k))+
      Tally.mark (finish (Gate.state a) (Gate.route (Gate.blocks k)))=date k-atGate k := by
    rw [w.2,w.1]
    have f : delay a+Tally.mark (Gate.state a)=1652 := by cases a <;> decide
    unfold date atGate start Gate.blocks
    omega
  have p := Path.station b c v (i:=station)
    (by rw [Gate.route,length];unfold Gate.blocks date rail station atGate start;omega)
    (by unfold station rail;omega)
  rw [w.1,show Tap.value (Gate.state a)=(!a) by cases a <;> decide] at p
  exact p

theorem untouched {i : Int} (e : x i=d) : put x i d=x := by
  funext y
  rw [put]
  split
  · subst y;exact e.symm
  rfl

theorem before {r : Nat} (h : Dark x t)
    (c : Path.Report (run x t) station r d) : Path.Report x station (t+r) d := by
  refine ⟨?_,by rw [run_add];exact c.2⟩
  intro i l b
  by_cases f : i<t
  · exact h i f b
  have u := c.1 (i-t) (by omega) b
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at u

end Rule30.HiddenFollow.Phase.Rotor.Cell
