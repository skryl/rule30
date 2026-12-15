import Rule30.PulseCycle
import Rule30.TwoReachMonitorSharp

/-!
Quantitative backward cancellation for the east side of a moving
interface. A return at lag p cannot persist through an arbitrarily
long east interval if the fixed western tail has a nonperiodic seam.
This uses the same left-permutive argument as Pulse.half_period but
forces the period all the way to the interface.
-/
namespace Rule30.Two.Reach.East
open Recurrent (frame translate)
open Rotor.Front.Pulse (extract extract_bound same_window finite_unique)
open Routing.Op (LeftEq)

def radius (p : Nat) := 2^(26*p)+19*p
def Pure (x : Row) := ∃ q : Nat, 0<q ∧ ∀ j : Int, j<0 → x (j-q)=x j

theorem monotone {p q : Nat} (h : p≤q) : radius p≤radius q := by
  have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (Nat.mul_le_mul_left 26 h)
  unfold radius;omega

private theorem along (x : Row) (n : Nat) (j a : Int) :
    Ruler.frame (fun i => x (i-a)) n j=Ruler.frame x n (j-a) := by
  rw [Ruler.frame,translate,Ruler.frame,show j+↑n-a=j-a+↑n by omega]

theorem west {x : Row} {p : Nat} (pos : 0<p)
    (h : ∀ i : Int, i < ↑(radius p) → frame x p i=x i) : Pure x := by
  let w := 26*p
  have law (j : Int) (l : j<↑(2^w:Nat)) :
      Ruler.frame x (13*p) j=x (j+19*(p:Int)) := by
    rw [← h (j+19*(p:Int)) (by unfold radius;unfold w at l;omega),Ruler.frame,frame,
      show j+19*(p:Int)-6*(p:Int)=j+↑(13*p:Nat) by omega]
  let f (n : Nat) := extract x n w
  obtain ⟨u,v,lt,lim,eq⟩ := Cascade.duplicate (2^w) f (fun _ => extract_bound _ _ _)
  let q := v-u
  have qpos : 0<q := by unfold q;omega
  refine ⟨q,qpos,?_⟩
  have extend (n : Nat) : ∀ j : Int, ↑v-↑n≤j → j<↑v+↑w → x j=x (j-q) := by
    induction n with
    | zero =>
      intro j lo hi
      have e := same_window (y:=x) (n:=w) (j:=↑v) (k:=↑u) eq.symm j (by omega) hi
      rwa [show j+(↑u-↑v)=j-↑q by unfold q;omega] at e
    | succ n ih =>
      intro j lo hi
      by_cases prior : ↑v-↑n≤j
      · exact ih j prior hi
      have near (i : Int) (a : j<i) (b : i≤j+↑w) : x i=x (i-q) :=
        ih i (by omega) (by omega)
      have e : Ruler.frame x (13*p) j=Ruler.frame (fun i => x (i-q)) (13*p) j := by
        rw [along,law j (by omega),law _ (by omega),
          show j-↑q+19*(p:Int)=j+19*(p:Int)-↑q by omega]
        exact near _ (by omega) (by unfold w;omega)
      exact finite_unique (fun i a b => near i a (by unfold w;omega)) e
  intro j hj
  exact (extend (↑v-j).toNat j (by omega) (by omega)).symm

theorem seam {x : Row} {n period : Nat} {i : Int} (hi : i<0)
    (tail : ∀ j : Int, j < -(n:Int) → x (j-period)=x j)
    (diff : x (i-period)≠x i) : ¬Pure x := by
  rintro ⟨q,hq,h⟩
  have jump (j : Int) (l : j<0) (k : Nat) : x (j-↑(k*q:Nat))=x j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Int.natCast_add,← Int.sub_sub,h _ (by omega),ih]
  have r : n≤n*q := Nat.le_mul_of_pos_right n hq
  apply diff
  rw [← jump (i-period) (by omega) n,← jump i hi n,
    show i-↑period-↑(n*q:Nat)=i-↑(n*q:Nat)-↑period by omega,tail _ (by omega)]

theorem distinct {x y : Row} {p : Nat} (h : LeftEq x y) (k : LeftEq (frame x p) y)
    (a : ¬Pure y) (v : 0<p) :
    ∃ i : Nat, i<radius p ∧ frame x p i≠x i := by
  apply Classical.byContradiction
  intro miss
  have rep := west (x:=x) v (by
    intro i l
    by_cases b : i<0
    · exact (k i b).trans (h i b).symm
    have e : frame x p i.toNat=x i.toNat :=
      Classical.byContradiction fun e => miss ⟨i.toNat,by omega,e⟩
    rwa [show (i.toNat:Int)=i by omega] at e)
  obtain ⟨q,t,e⟩ := rep
  exact a ⟨q,t,fun j l => (h _ (by omega)).symm.trans ((e j l).trans (h j l))⟩

end Rule30.Two.Reach.East
