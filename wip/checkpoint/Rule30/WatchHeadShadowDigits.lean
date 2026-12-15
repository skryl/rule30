import Rule30.WatchHeadShadowClock

/-! A snapshot of the new register contains the elapsed count,
to any precision. The conclusion applies at arrival of the old
signal even through a second independently running comparison. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

private theorem lawful_id : Arithmetic.Unitriangular id := fun _ _ _ _ => rfl

namespace Receiver

variable (e : Receiver)

def count (x : Row) (w : Nat) := e.clock.decode id (e.register x) w
def ray (i : Nat) := e.j-1-↑(e.clock.tap i)
def spacing (i : Nat) := 15*2^i

theorem state (m : Nat) : e.clock.state m=e.register (e.phase m) := e.returns m

theorem decode (x : Row) (w m : Nat) (h : Below x (e.phase m) e.j) :
    e.count x w=m%2^w := by
  apply e.clock.read lawful_id
  intro i _
  rw [Odometer.Clock.sample,id,e.state,register,register,h _ (by omega)]

theorem bounded (i : Nat) : e.j-1-↑(e.bound (2^i))≤e.ray i ∧ e.ray i<e.j-↑i := by
  have l : i≤e.clock.tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := e.clock.grows i;omega
  have a : e.clock.tap i≤e.witness (2^i) := e.clock.bounded i
  have b : e.witness (2^i)≤e.bound (2^i) := (Odometer.first_spec ..).1
  unfold ray
  omega

theorem earlier {i k : Nat} (h : i<k) : e.ray k<e.ray i := by
  have := e.clock.increasing h
  unfold ray
  omega

theorem changed (i : Nat) : Rightmost (frame e.seed (spacing i)) e.seed (e.ray i) := by
  have a := e.clock.high i
  have b := e.clock.prior i
  rw [e.state] at a b
  constructor
  · intro eq
    change (frame e.seed (spacing i) (e.ray i) ^^ e.seed (e.ray i))=true at a
    simp [eq] at a
  intro k l
  by_cases c : e.j≤k
  · exact e.reset _ k c
  have d := b (e.j-1-k).toNat (by unfold ray at l;omega)
  rw [register,show e.j-1-↑(e.j-1-k).toNat=k by omega] at d
  exact (show ∀ u v : Bool,(u ^^ v)=false → u=v by decide) _ _ d

theorem shift (i t : Nat) : Rightmost (frame e.seed (spacing i+t)) (frame e.seed t)
    (e.ray i) := by rw [add];exact front (e.changed i) t

theorem intact (i m t : Nat) (k : Int) (l : e.ray i<k) :
    frame e.seed (spacing i*m+t) k=frame e.seed t k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (spacing i*m),Nat.add_assoc]
    exact ((e.shift i _).2 _ l).trans ih

theorem value (i m t : Nat) :
    frame e.seed (spacing i*m+t) (e.ray i)=
      (frame e.seed t (e.ray i) ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (spacing i*m),Nat.add_assoc]
    have k := (e.shift i (spacing i*m+t)).1
    rw [ih] at k
    by_cases a : m%2=1
    · rw [show (m+1)%2=0 by omega]
      simpa [a] using k
    rw [show (m+1)%2=1 by omega]
    simpa [a] using (show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ k

end Receiver

theorem captured {a : Stage} {as : Script} {us : Program} {x : Row} {j : Int} {q : Bool}
    (h : Running x j q (a::as) us) (ok : a.valid q) (g : HeadFork.valid false as)
    (m w : Nat) (l : m≤a.due q) :
    (after a j as us g).count (frame x (a.time+15*m)) w=m%2^w :=
  (after a j as us g).decode _ _ _ (shadow h ok g (by omega))

theorem full {a : Stage} {as : Script} {us : Program} {x : Row} {j : Int} {q : Bool}
    (h : Running x j q (a::as) us) (ok : a.valid q) (g : HeadFork.valid false as)
    (w : Nat) (l : a.due q<2^w) :
    (after a j as us g).count (frame x (a.time+15*a.due q)) w=a.due q := by
  rw [captured h ok g _ _ (Nat.le_refl _),Nat.mod_eq_of_lt l]

end Rule30.HeadShadow
