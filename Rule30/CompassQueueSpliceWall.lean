import Rule30.CompassQueueSplice
import Rule30.CompassQueueRegister

/-! A periodic left tail that supplies a changed site at every
dyadic offset. Any intervening finite word can be installed between
this tail and the retained part of the Queue header. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
open CTS (Program)
open Ruler (frame)

def wall (a : Int) : Row := fun i => decide ((i-a)%5<3)

theorem travel (a : Int) (t : Nat) (i : Int) :
    frame (wall a) t i=wall a (i-2*↑t) := by
  induction t generalizing i with
  | zero => simp [Ruler.origin]
  | succ t ih =>
    rw [Ruler.add]
    change step (frame (wall a) t) (i+1)=_
    rw [step,ih,ih,ih]
    apply Bool.eq_iff_iff.mpr
    simp [localRule,wall]
    rw [Bool.eq_iff_iff]
    simp
    omega

theorem coprime (k : Nat) : 2^k%5≠0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem speed (p : Program) (j : Nat) : (panel p).P*2^j%5≠0 := by
  change 2*2^((data p).length+2-3)*2^4*2^j%5≠0
  rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add]
  exact coprime _

def testSite (a : Int) (t : Nat) :=
  a-5*(↑t+1)+(if t%5=1 ∨ t%5=3 then (0:Int) else 2)

theorem interior (a : Int) (t : Nat) : testSite a t+2*↑t<a := by
  unfold testSite;split <;> omega

theorem changed {u : Row} {a : Int} (left : ∀ i<a, u i=wall a i)
    {t : Nat} (h : t%5≠0) :
    frame u t (testSite a t)≠u (testSite a t) := by
  have b := interior a t
  have z : frame u t (testSite a t)=frame (wall a) t (testSite a t) :=
    light_cone (fun i _ _ => left i (by omega))
  rw [z,travel,left _ (by omega)]
  intro eq
  have := Bool.eq_iff_iff.mp eq
  simp only [wall,decide_eq_true_eq] at this
  unfold testSite at this
  split at this <;> omega

def gap (p : Program) (k : Nat) (a : Int) (j : Nat) :=
  ((panel p).tap k-testSite a ((panel p).P*2^j)).toNat

def patch (p : Program) (E k : Nat) (a : Int) (y : Row) : Row :=
  fun i => if i<a then wall a i else if i<(panel p).tap k then y i else (panel p).stream E i

def insert (p : Program) (E k : Nat) (a : Int) (ha : a≤(panel p).tap k) (y : Row) :
    Splice where
  q := panel p
  u := patch p E k a y
  k := k
  E := E
  B := gap p k a
  h i hi := by rw [patch,if_neg (by omega),if_neg (by omega)]
  L j := by
    have b := interior a ((panel p).P*2^j)
    rw [gap,show (panel p).tap k-↑((panel p).tap k-testSite a
      ((panel p).P*2^j)).toNat=testSite a ((panel p).P*2^j) by omega]
    exact changed (a:=a) (fun i h => by rw [patch,if_pos h]) (speed p j)

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice
