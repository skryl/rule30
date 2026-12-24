import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeBlank
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeSlope
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteCover

/-! A fixed receiver can look straight through a panel that actually paid its full extra charge. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

open Rearm (West)
open Token

variable {x y : Row} {n m p k r t s z : Nat} {a b c : Bool} {u : List Token}

/-- The older bound used only the nominal speed, sufficient for a single selector. -/
theorem coverCharged (g : Pair.Signal x n p t (some a)) (q : Quiet y n p)
    (v : Pair.Stack x n p (path r)) (w : Pair.Stack y n p (path r))
    (v' : Packed x (n+199+481*r) (p+1+4*r) (List.replicate z false))
    (w' : Packed y (n+199+481*r) (p+1+4*r) (List.replicate z false))
    (j : West x n=West y n) (l : 2≤n) (e : n≤m)
    (i : s≤t+344*r+29*(r*a.toNat)+144+488*z)
    (d : s+n+472+137*r+55+227*z≤t+m+29*(r*a.toNat)) :
    West (frame x s) m=West (frame y s) m := by
  cases a with
  | false =>
    simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at i d
    exact coverLine g q v w v' w' j l e i d
  | true =>
    simp only [Bool.toNat_true,Nat.mul_one] at i d
    induction r generalizing n p t with
    | zero =>
      exact coverLine g q v w v' w' j l e (by omega) (by omega)
    | succ r ih =>
      by_cases f : m<n+481
      · exact (Tile.startTogether j l g.prior q).spread (by omega)
      rw [path,List.replicate_succ,List.cons_append] at v w
      rw [show n+199+481*(r+1)=n+481+199+481*r by omega,
          show p+1+4*(r+1)=p+4+1+4*r by omega] at v' w'
      have h := Pair.useBit g l v.1
      simp only [Bool.toNat_true,Nat.mul_one] at h
      have useSpan : Pair.Op.use.span=481 := rfl
      exact ih (g:=h) (q:=idle (o:=.use) w.1 q) (v:=v.2) (w:=w.2) (v':=v') (w':=w')
        (j:=Tile.farther j (by omega)) (l:=by omega) (e:=by omega) (i:=by omega) (d:=by omega)

theorem panelCover (g : Panel x n r a b) (h : Panel y n r a b) (l : 2≤n)
    (f : Arrival x n 23 (6+29*k)) (q : Quiet y n 23)
    (w : West x n=West y n) (v : Line n k t m c (Token.panel r a b::u))
    (e : n≤m) (d : m<n+width r) : West (frame x t) m=West (frame y t) m := by
  by_cases z : m<n+2838
  · exact (Tile.startTogether w l f.prior q).spread (v.front e z)
  obtain ⟨p,i⟩ := v.charge d
  exact coverCharged (g.pulse l f) (Route.quiet h.front h.command q)
    g.bank h.bank (z:=compensate r) g.pads h.pads
    (Tile.farther w (by omega)) (by omega) (by omega) p i

def Match (c : Bool) (x : Row) (m : Nat) :=
  if c then Tile.Mark.present x m else Tile.Negative.present x m

theorem unseen (g : Blank x n p) (d : n≤m) (c : Bool) : ¬Match c x m := by
  cases c
  · exact g.no _ d
  exact g.yes _ d

theorem transfer (e : West x m=West y m) (g : ¬Match c y m) : ¬Match c x m := by
  intro a
  apply g
  cases c with
  | false =>
    intro i l
    change West y m i=_
    rw [←e]
    exact a i l
  | true =>
    intro i l
    change West y m i=_
    rw [←e]
    exact a i l

theorem race (l : 2≤n) (w : West x n=West y n) (g : Strip x n 3741 (Tile.dawn b))
    (f : Arrival x n 23 (6+29*k)) (q : Quiet y n 23) :
    Tile.Race (frame x 6) (frame y 6) n k b := by
  have v : Before x n 23 6 := fun i h => f.prior i (by omega)
  refine ⟨l,Tile.startTogether w l v q 6 (by decide),awaken g f,Rearm.ready f,?_⟩
  intro i
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (q _).trans (clock_congr (by omega))

theorem previous (l : 2≤n) (w : West x n=West y n)
    (g : Strip x n 3741 (Tile.dawn b)) (f : Arrival x n 23 (6+29*k))
    (q : Quiet y n 23) (e : ¬Match c (frame y t) (n+r))
    (d : Line n k t (n+r) c (Token.literal b::u)) (z : r<3741) :
    ¬Match c (frame x t) (n+r) := by
  by_cases a : t≤6
  · exact transfer (Tile.startTogether w l f.prior q |>.spread (by omega)) e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤t)
  have v := race l w g f q
  have h := d.literal
  rw [Ruler.add] at e ⊢
  cases c with
  | false =>
    simp only [Bool.toNat_false] at h
    exact Tile.Negative.earlier v e z (by omega)
  | true =>
    simp only [Bool.toNat_true] at h
    exact v.earlier e z (by omega)

theorem withinLeaf (l : 2≤n) (w : West x n=West y n)
    (g : Strip x n 3741 (Tile.dawn b)) (f : Arrival x n 23 (6+29*k))
    (q : Quiet y n 23) (e : ¬Match c (frame y t) (n+r))
    (d : Line n k t (n+r) c []) (z : t<1025+29*k) :
    ¬Match c (frame x t) (n+r) := by
  by_cases a : t≤6
  · exact transfer (Tile.startTogether w l f.prior q |>.spread (by omega)) e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤t)
  have v := race l w g f q
  rw [Line,rays,periods] at d
  rw [Ruler.add] at e ⊢
  cases c with
  | false =>
    simp only [Bool.toNat_false] at d
    exact Tile.Negative.before v e (by omega) (by omega)
  | true =>
    simp only [Bool.toNat_true] at d
    exact v.before e (by omega) (by omega)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
