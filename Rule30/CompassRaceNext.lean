import Rule30.CompassRaceRead

/-!
The last contact is confirmed strictly before any new competitor
opens. No assumption about the size of subsequent appends is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open CTS (Program)
open Ring (row scale)
open Queue (install)

theorem later {x : Row} {s : Int} {u t v : Nat} {cs : List Nat}
    (a : Ready x s u cs t) (h : t≤v) : Ready x s u cs v := by
  intro n g
  obtain ⟨d,f,w⟩ := a n g
  exact ⟨_,f,Nat.lt_of_lt_of_le w h⟩

theorem ringNext {j t : Nat} {b : Bool} {w : Word} {d : Ring.Bank}
    (e : Ring.Event d (row j (b::w)) t) :
    Ready (row j (b::w)) (-2) (32*scale j) five (32*t+32*scale (j+1)) := by
  obtain ⟨_,a,_,h,_,rfl⟩ := e
  have := (Ring.unique h (Ring.pop ..)).2
  exact later (ringInTime j b w) (by omega)

theorem queueNext (p : Program) (j : Nat) (b : Bool) (w : Word) :
    let q := Queue.panel p
    Ready (install p j (b::w)) (-2) (unit q j) three
      (q.P*Queue.cost p j b w+unit q (j+3)) := by
  apply later (queueInTime p j b w)
  rw [Queue.cost,Nat.mul_add]
  omega

def Opens (f : Sensor) (x : Row) (i : Int) (after t : Nat) :=
  after≤t ∧ f (run x t) i=true ∧ ∀ a, after≤a → a<t → f (run x a) i=false

theorem remaining {x : Row} {r : Int} {f : Sensor} {u n t v : Nat}
    (e : Exact f x r) (h : v≤t+u) (a : 0<n) :
    Opens f x (r+↑(t+u*n:Nat)) v (t+u*n) := by
  have k := e (t+u*n)
  have := Nat.le_mul_of_pos_right u a
  exact ⟨by omega,k.1,fun i _ g => k.2 i g⟩

theorem oneMoreRing {j t : Nat} {b : Bool} {w : Word} {d : Ring.Bank}
    (e : Ring.Event d (row j (b::w)) t) :
    ∃ v, Ready (row j (b::w)) (-2) (32*scale j) five v ∧
    ∀ n∈five, Opens Beam.trigger (row j (b::w))
      (6+↑(32*t+32*scale (j+1)*n:Nat)) v (32*t+32*scale (j+1)*n) := by
  exact ⟨_,ringNext e,fun n g => remaining (ringGate _ _) (Nat.le_refl _) (candidates n g).1⟩

theorem oneMoreQueue (p : Program) (j : Nat) (b : Bool) (w : Word) :
    let q := Queue.panel p
    let t := q.P*Queue.cost p j b w
    let u := unit q (j+3)
    ∃ v, Ready (install p j (b::w)) (-2) (unit q j) three v ∧
      ∀ n∈three, Opens gate (install p j (b::w))
        (Queue.stop p+↑(t+u*n:Nat)) v (t+u*n) := by
  exact ⟨_,queueNext p j b w,
    fun n g => remaining (queueGate _ _ _) (Nat.le_refl _) (range n g).1⟩

end Rule30.Rotor.Front.Pair.Compass.Race
