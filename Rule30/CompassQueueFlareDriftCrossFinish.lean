import Rule30.CompassQueueFlareDriftCrossPairs

/-! Both equality cases regenerate a productive pair loop. For unequal bits the first empty date depends only on the three lengths. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}

theorem drain (a : Bool) (n : Nat) :
    ∃b,Transit (cfg a (zeros n)) n (cfg b []) := by
  by_cases e : n%2=0
  · have z := (removeEven a (n/2)).done
    rw [show 2*(n/2)=n by omega,zeroSize] at z
    exact ⟨a,z⟩
  have z := (removeOdd a (n/2)).done
  rw [show 2*(n/2)+1=n by omega,zeroSize] at z
  exact ⟨!a,z⟩

theorem drainPairs (n : Nat) :
    ∃b,Transit (Scan.high (pairs n)) (3*n) (cfg b []) := by
  have e := (collapse n).done
  rw [Scan.pairs_length] at e
  obtain ⟨b,z⟩ := drain true n
  rw [show 3*n=2*n+n by omega]
  exact ⟨b,e.trans z⟩

def start (r s t : Nat) (a b : Bool) := Scan.low (input r s t a b)
def pivot (r k : Nat) := 2*r+k
def dateAt (r s t : Nat) := 9*r+10*s+7*t+16

theorem gathered (r s t : Nat) (a b : Bool) :
    let k := gap s a b
    Transit (start r s t a b) (2*r+4*s+2*t+6+(2*r+2*k+2*t+4))
      (Scan.low (folded r k t)) := by
  have z := (firstPass r s t a b).done.trans (secondPass r (gap s a b) t).done
  rw [size,wovenSize] at z
  exact z

theorem rearrange (f : Pass false (zeros k) a []) (r t : Nat) :
    Transit (Scan.low (folded r k t)) (pivot r k) (cfg a (pairs (t+r+1))) := by
  have z := ((rotate r).thenPass f) (pairs (t+1))
  rw [List.length_append,Scan.pairs_length,zeroSize,List.append_nil,pairsJoin,
    show t+1+r=t+r+1 by omega] at z
  exact z

theorem firstEmpty (e : a≠b) (r s t : Nat) :
    First (fun j => CTS.halted (Scan.source (input r s t a b) j)) (dateAt r s t) := by
  have z := gathered r s t a b
  dsimp only at z
  rw [show gap s a b=2*s+1 by cases a <;> cases b <;> simp_all [gap]] at z
  have c := z.trans (rearrange (removeOdd false s) r t)
  obtain ⟨u,f⟩ := drainPairs (t+r+1)
  have v := c.trans f
  rw [show 2*r+4*s+2*t+6+(2*r+2*(2*s+1)+2*t+4)+pivot r (2*s+1)+
      3*(t+r+1)=dateAt r s t by unfold pivot dateAt;omega] at v
  exact v.first (by cases u <;> rfl)

theorem productive (r s t : Nat) (a : Bool) :
    ∀j,¬CTS.halted (Scan.source (input r s t a a) j) := by
  have z := gathered r s t a a
  dsimp only at z
  rw [show gap s a a=2*(s+a.toNat) by unfold gap;omega] at z
  have c := z.trans (rearrange (removeEven false (s+a.toNat)) r t)
  exact c.always (fun j => ((Scan.forever (t+r)).2 j).1)

theorem classification (r s t : Nat) (a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial Duet.table (input r s t a b)) ↔ a≠b := by
  by_cases e : a=b
  · subst b
    exact iff_of_false (fun ⟨j,z⟩ => productive r s t a j z) (by simp)
  exact iff_of_true ⟨_,(firstEmpty e r s t).1⟩ e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
