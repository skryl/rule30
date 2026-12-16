import Rule30.MovingReelBallot

/-!
Independent empty slots, high candidates and low candidates. A later
low candidate can no longer issue a report after a high has won.
-/
namespace Rule30.MovingReel.Ballot
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Cancel.Feedback.Cascade (Low Stamp Mount load pull)
open Gauge (base check pulse window Shield Clear)

abbrev Code := List (Option Bool)

def probe (y : Row) : Row := fun j=>if j<6 then load locked 143 y j else base j

def push : Option Bool → Row → Row
  | none => Gauge.put false
  | some true => Gauge.put true
  | some false => probe

def seed : Code → Row
  | [] => base
  | b::u => push b (seed u)

def Marked (z y : Row) := Low z y ∧ Shield z

variable {x y z : Row} {u : Code} {k : Nat} {j : Int}

theorem edge (y : Row) (l : -183<j) : probe y j=check j := by
  rw [probe]
  split
  · have q := (pull locked 143 y).2 0 (by decide) j (by omega)
    rw [run,run,locked,arm,if_pos (by omega)] at q
    exact q
  exact (Gauge.openField (by omega)).symm

theorem clear (u : Code) : Clear (seed u) := by
  cases u with
  | nil => exact fun _ _=>rfl
  | cons b u =>
    cases b with
    | none => exact Gauge.clearEach _ _
    | some b =>
      cases b
      · intro j l
        rw [seed,push,edge _ (by omega),Gauge.openField (by omega)]
      exact Gauge.clearEach _ _

theorem shadow (y : Row) (l : -183+↑k<j) : run (probe y) k j=run check k j := by
  apply light_cone
  exact fun _ w _=>edge _ (by omega)

theorem wins (y : Row) : first (probe y) 163 := by
  have f (k : Nat) (g : k≤163) : lit (run (probe y) k) ↔ lit (run check k) := by
    rw [lit,lit,shadow _ (by omega),shadow _ (by omega),shadow _ (by omega),shadow _ (by omega)]
  exact ⟨(f 163 (by decide)).mpr Gauge.firstCheck.1,fun k l h=>
    Gauge.firstCheck.2 k l ((f k (by omega)).mp h)⟩

theorem mount (b : Bool) (y : Row) :
    Mount (Gauge.wire b) y (Gauge.wire b) (Gauge.put b y) 143 := by
  refine ⟨fun _ _=>rfl,?_,fun _ _ _ _=>rfl⟩
  intro j l
  exact (pull (Gauge.wire b) 143 y).2 0 (Nat.zero_le _) _ (by omega)

theorem quietSlot (b : Bool) (y : Row) (l : k≤143) : ¬lit (run (Gauge.put b y) k) := by
  rw [(mount b y).dark (by omega)]
  exact Gauge.idle l b

theorem blank (c : Clear y) : run (Gauge.put false y) 143=y := by
  funext j
  have m := mount false y
  by_cases l : j<6
  · exact m.endLow (fun _ h t=>(c _ h).trans (Gauge.returns _ _ t).symm) _ l
  rw [m.above (by omega),Gauge.blankReturn,c _ (by omega)]

theorem set (c : Clear y) : Marked (run (Gauge.put true y) 143) y := by
  have m := mount true y
  refine ⟨m.endLow (fun _ h t=>(c _ h).trans (Gauge.returns _ _ t).symm),?_⟩
  rw [Shield,m.sameStamp (Nat.le_refl 143) _,Gauge.pulseReturn]
  exact legal

theorem Marked.put {b : Bool} (a : Marked z (Gauge.put b y)) (c : Clear y) :
    Marked (run z 143) y ∧ ∀k≤143,¬lit (run z k) := by
  have m := Gauge.mounted a.1 a.2
  refine ⟨⟨m.endLow (fun _ h t=>(c _ h).trans (Gauge.returns _ _ t).symm),?_⟩,?_⟩
  · rw [Shield,m.sameStamp (Nat.le_refl 143) _]
    exact Gauge.restored a.2 _
  intro k w
  rw [m.dark (by omega)]
  have g := Gauge.aligned a.2 w b
  rw [lit,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  exact Gauge.idle w b

theorem Marked.next {b : Option Bool} (a : Marked z (seed (b::u))) :
    Marked (run z 143) (seed u) ∧ ∀k≤143,¬lit (run z k) := by
  cases b with
  | none => exact Marked.put (b:=false) a (clear u)
  | some b =>
    cases b
    · have p : Low z (load locked 143 (seed u)) := by
        intro j l;rw [a.1 j l,seed,push,probe,if_pos l]
      have q := rejected a.2 p (clear u)
      exact ⟨⟨q.1,q.2.1⟩,q.2.2⟩
    exact Marked.put (b:=true) a (clear u)

theorem Marked.quiet (a : Marked z (seed u)) (k : Nat) : ¬lit (run z k) := by
  induction u generalizing z k with
  | nil =>
    have e : z=Cancel.Feedback.Cascade.mask 314 z := by
      funext j
      rw [Cancel.Feedback.Cascade.mask]
      split
      · exact a.1 _ (by omega)
      rfl
    rw [e]
    exact (Stamp.after a.2 _).1.quiet (by decide) (by unfold Cancel.color;omega)
  | cons b u ih =>
    by_cases w : k≤143
    · exact a.next.2 k w
    rw [show k=143+(k-143) by omega,run_add]
    exact ih a.next.1 _

end Rule30.MovingReel.Ballot
