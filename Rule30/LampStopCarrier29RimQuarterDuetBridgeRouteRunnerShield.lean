import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerChecks

/-! Clock-free protection for any finite western prefix.
A preload is normalized by a whole number of idle periods, so there
is no exception for the startup time of a later component. -/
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
set_option maxRecDepth 2700
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (West carrier preload prep)
variable {x y : Row} {s : RingScan.Tape} {n m w p q i j r t k : Nat}

structure Clear (x : Row) (n p r : Nat) : Prop where
  head : Strip x n 12 (edge p)
  avoid : ∀j<r,¬Tile.Mark.present x (n+j)

structure Safe (p : Nat) (s : RingScan.Tape) (r : Nat) : Prop where
  fixed : roll p s=s
  clear : ∀{x n},2≤n → West x n=s → Quiet x n p → ∀t,Clear (frame x t) n (p+t) r

theorem Clear.copy (a : Clear x n p r) (e : West x n=West y n) (f : p%29=q%29) :
    Clear y n q r := by
  refine ⟨?_,fun j l h => a.avoid _ l ?_⟩
  · rw [Strip,←e,←edge_time f]
    exact a.head
  intro i u
  rw [Nat.add_assoc]
  change West x n (j+i)=_
  rw [e]
  change y (-↑(n+(j+i):Nat))=_
  rw [←Nat.add_assoc]
  exact h i u

theorem Clear.add (a : Clear x (n+m) q r) (g : Guard w m p q) (b : Strip x n m w) :
    Clear x n p (m+r) := by
  have d := g.width
  refine ⟨(b.take (z:=12) (by omega)).residue g.initial,?_⟩
  intro j l
  by_cases z : m≤j
  · rw [show n+j=n+m+(j-m) by omega]
    exact a.avoid _ (by omega)
  intro v
  apply Tile.Mark.miss g.yes (show 3741-m+j<3741 by omega)
  intro i h
  rw [patch,Nat.testBit_shiftLeft,decide_eq_true (by omega : 3741-m≤i+(3741-m+j)),
    Bool.true_and,show i+(3741-m+j)-(3741-m)=i+j by omega,
    Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  have e := v i h
  by_cases f : i+j<m
  · simp only [decide_eq_true f,Bool.true_and,decide_eq_false (by omega : ¬m≤i+j),
        Bool.false_and,Bool.or_false]
    rw [show n+j+i=n+(i+j) by omega] at e
    exact (b _ f).symm.trans e
  simp only [decide_eq_false f,Bool.false_and,decide_eq_true (by omega : m≤i+j),
    Bool.true_and,Bool.false_or]
  rw [show n+j+i=n+m+(i+j-m) by omega] at e
  exact (a.head _ (by omega)).symm.trans e

theorem Safe.join (a : Safe q s r) (f : Pass w m p q) (l : 12≤m ∧ m≤3741)
    (g : Protected w m p q) :
    Safe p (Rec.concat w.testBit m s) (m+r) := by
  refine ⟨by rw [rollStrip f,a.fixed],?_⟩
  intro x n u h b t
  have v : Strip x n m w := by
    rw [Strip,h]
    exact fun _ l => if_pos l
  have y := f.still v (t:=t) (fun i _ => b i)
  have z := a.clear (n:=n+m) (by omega) (by rw [dropWest,h,Rec.tail]) (f.silent v b) t
  have k := Route.small l (g ⟨t%29,by omega⟩)
  exact z.add (k.period (by dsimp;omega) (by dsimp;omega)) y

theorem idlePeriod (l : 2≤n) (b : Quiet x n p) (h : roll p (West x n)=West x n)
    (t j : Nat) : West (frame x (t+29*j)) n=West (frame x t) n := by
  have y : West (frame x 29) n=West x n := by
    have u := unwind (x:=x) (p:=p) (fun i _ => b i) l
    have f := congrArg (fillTrace (carrier p 29).reverse) (u.trans h.symm)
    unfold roll preload at f
    rw [Repeat.packed,Repeat.packed] at f
    exact f
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show t+29*(j+1)=29+(t+29*j) by omega,Ruler.add,←ih]
    exact Tile.sameAfter y l (p:=p) (fun i _ => later b (by omega) i) (fun i _ => b i)

theorem Safe.pre (a : Safe q s r) (e : (p+k)%29=q%29) :
    Safe p (preload (carrier p k) s) r := by
  have f : roll p (preload (carrier p k) s)=preload (carrier p k) s := by
    rw [shiftPreload e,a.fixed]
  refine ⟨f,?_⟩
  intro x n l h b t
  have y := Rearm.release l (Before.seen (p:=p) (t:=k) (fun i _ => b i)) h
  rw [show (carrier p k).length=k by simp [carrier]] at y
  have v := a.clear l y (later b e) (t+28*k)
  apply v.copy _ (by omega)
  rw [←Ruler.add,show k+(t+28*k)=t+29*k by omega]
  exact idlePeriod l b (by rw [h,f]) _ _

theorem Safe.tile (a : Safe 0 s r) (f : Pass w m p q) (l : 12≤m ∧ m≤3741)
    (g : Protected w m p q) (e : (q+k)%29=0) :
    Safe p (prep w m (carrier q k) s) (m+r) :=
  (a.pre (k:=k) e).join f l g

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
