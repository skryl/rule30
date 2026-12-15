import Rule30.CompassBellApertureGeneration
import Rule30.WatchFarCode

/-!
A stationary 01 alarm for the nonregular comparison family. The
two unary lengths occupy opposite sides of the station. The low
digits of the generated counts are two literal cells. Their XOR
survives an arbitrary common distance to the same receiver.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical

open Watched (alarm)
open Watched.Control (First probe)
open Watched.Control.Twelve

def depth (c m : Nat) := 2*(c+m)
def payload (p q : Bool) := Cargo.load 6 p q

def row (c m n : Nat) (p q : Bool) :=
  Cargo.runFrom (depth c m) (depth c n) (payload p q) probe

theorem ready (p q : Bool) : Cargo.present (payload p q) 6 p q := by
  simpa only [Nat.mul_zero,Nat.add_zero] using Cargo.encode 6 p q 0

theorem ports (c m n : Nat) (p q : Bool) :
    row c m n p q (33+↑(12*depth c m))=p ∧
    row c m n p q (34+↑(12*depth c m))=q :=
  Cargo.ports (ready p q) _ _ _

theorem carried (c m : Nat) (p q : Bool) :
    phase (Watched.Gates.result 6 p q) (depth c m)=(p ^^ q) := by
  have e : depth c m%2=0 := by unfold depth;omega
  rw [phase,e]
  cases p <;> cases q <;> decide +kernel

theorem received (c m : Nat) (p q : Bool) :
    let x := row c m m p q
    let t := 30*depth c m+90
    run x t 2=(p ^^ q) ∧ ∀ i<t, ¬alarm.fires (run x i) := by
  obtain ⟨a,b⟩ := Cargo.arrived (ready p q) (depth c m) probe
  rw [carried] at a
  exact ⟨by dsimp only [row];rw [b.eq];exact Watched.Control.Store.stored _ a,b.silent⟩

theorem exact (c m n : Nat) (p q : Bool) :
    let x := row c m n p q
    if m<n then First x (30*depth c m+60)
    else if n<m then First x (30*depth c n+61)
    else if p=q then ¬alarm.eventually x
    else First x (30*depth c m+91) := by
  dsimp only
  split
  · exact Cargo.short (ready p q) (by unfold depth;omega) _
  split
  · exact Cargo.long (ready p q) (by unfold depth;omega) _
  have u : n=m := by omega
  subst n
  obtain ⟨a,b⟩ := Cargo.arrived (ready p q) (depth c m) probe
  rw [carried] at a
  split
  · rename_i e
    rw [show (p ^^ q)=false by rw [e];cases q <;> rfl] at a
    exact mt b.eventual.mp (Watched.Control.skip a.value)
  rename_i e
  rw [show (p ^^ q)=true by cases p <;> cases q <;> simp_all] at a
  exact b.completes (n:=1) (Watched.Control.take a.value)

theorem correct (h c m n : Nat) (p q : Bool) :
    Reaches (source h m n p q) ↔ alarm.eventually (row c m n p q) := by
  rw [verdict]
  have v := exact c m n p q
  dsimp only at v
  split at v
  · exact iff_of_true (.inl (by omega)) ⟨_,v.1⟩
  split at v
  · exact iff_of_true (.inl (by omega)) ⟨_,v.1⟩
  split at v
  · rename_i e
    exact iff_of_false (by simp [e,show m=n by omega]) v
  exact iff_of_true (.inr ‹p≠q›) ⟨_,v.1⟩

theorem decisive (c m : Nat) (p q : Bool) (r k : Nat) (e : depth c m=r+k+1) :
    let x := row c m m p q
    let y := run x (60+30*r)
    let i := (16:Int)+↑(12*k)
    y i=phase (p ^^ q) r ∧
      (alarm.eventually (Watched.flip y i) ↔ ¬alarm.eventually x) := by
  have g := Cargo.decisive (ready p q) r k
  dsimp only at g
  have a : Watched.Gates.result 6 p q=(p ^^ q) := by cases p <;> cases q <;> decide +kernel
  rw [a,←e] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical
