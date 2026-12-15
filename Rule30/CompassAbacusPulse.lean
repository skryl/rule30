import Rule30.CompassAbacusDate

/-!
A terminal opening is already a physical empty launch. Its raw
three taps and every other cell of the same moving row also recur
on unrelated runs. The certified date cannot be discarded.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

open Queue (panel launch install)
open Ruler (frame)

def lastRow (p : Program) (n : Nat) := install (compile p) (3*n+3) []

def sample (p : Program) (s : State) (n t k : Nat) :=
  run (row p s) t ((panel (compile p)).tap (3*n+k)+(t:Int))

def pattern (p : Program) (s : State) (n t : Nat) :=
  sample p s n t 1=false ∧ sample p s n t 2=false ∧ sample p s n t 3=true

theorem present (p : Program) (s : State) (n t : Nat) (h : elapsed p s n t) :
    frame (row p s) t=lastRow p n := by
  let q := panel (compile p)
  have k : 0<q.P := q.e.positive q.i
  change q.P*origin p s+t=q.P*8^(n+1) at h
  have l : origin p s≤8^(n+1) := Nat.le_of_mul_le_mul_left (by omega : q.P*origin p s≤q.P*8^(n+1)) k
  let r := 8^(n+1)-origin p s
  have e : origin p s+r=8^(n+1) := Nat.add_sub_of_le l
  have f : t=q.P*r := by rw [←e,Nat.mul_add] at h;omega
  rw [row,Queue.encoded,f]
  change q.after (q.stream (origin p s)) r=q.stream (launch (3*n+3) [])
  rw [q.clock,e,Queue.vacant,←Nat.mul_succ,Nat.pow_mul]

theorem literal (p : Program) (s : State) (n t : Nat) (h : elapsed p s n t) :
    pattern p s n t ∧
    Queue.Event (period p) (header p) (frame (row p s) t) true (Queue.skip (3*n+3) false) := by
  let q := panel (compile p)
  have f : ∀ k, sample p s n t k=lastRow p n (q.tap (3*n+k)) :=
    fun k => congrFun (present _ _ _ _ h) _
  have g := q.nextRay (3*n) []
  refine ⟨⟨(f 1).trans g.1,(f 2).trans g.2,(f 3).trans (q.touched ..).2⟩,?_⟩
  rw [present _ _ _ _ h]
  exact (Queue.last ..).mpr ⟨rfl,rfl⟩

theorem actual (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔
      ∃ n t, check p s n t ∧ period p ∣ n+1 ∧ pattern p s n t ∧
        frame (row p s) t=lastRow p n := by
  constructor
  · intro h
    obtain ⟨t,f⟩ := (announce p s).mp h
    rw [Queue.announce,Queue.anyBound] at f
    obtain ⟨n,_,g⟩ := f
    obtain ⟨a,b⟩ := (timely p s n t).mp g
    exact ⟨n,t,g,normalized _ _ _ a,(literal _ _ _ _ b).1,present _ _ _ _ b⟩
  rintro ⟨n,t,g,_⟩
  have f := ((timely _ _ _ _).mp g).1
  exact (singleton p s).mpr ⟨n,by rw [trace,f.reach];rfl⟩

theorem later (p : Program) (s : State) (k : Nat) :
    ∃ n t, k≤n ∧ period p ∣ n+1 ∧ elapsed p s n t ∧ pattern p s n t ∧
      frame (row p s) t=lastRow p n := by
  let m := period p*(origin p s+k+1)
  let n := m-1
  have b : origin p s+k+1≤m := Nat.le_mul_of_pos_left _ (period_pos p)
  have z : n+1=m := by unfold n;omega
  have d : period p ∣ n+1 := by rw [z];exact Nat.dvd_mul_right ..
  have r : origin p s≤8^(n+1) := by
    rw [z,show 8=(2:Nat)^3 by rfl,←Nat.pow_mul]
    have := Nat.lt_two_pow_self (n:=3*m)
    omega
  let t := (panel (compile p)).P*(8^(n+1)-origin p s)
  have h : elapsed p s n t := by
    rw [elapsed,show t=_ from rfl,←Nat.mul_add,Nat.add_sub_of_le r]
  exact ⟨n,t,by omega,d,h,(literal _ _ _ _ h).1,present _ _ _ _ h⟩

theorem falsePositive (p : Program) (s : State)
    (h : ¬Halts (step p) (stopped p) s) (k : Nat) :
    ∃ n t, k≤n ∧ period p ∣ n+1 ∧ elapsed p s n t ∧ pattern p s n t ∧
      frame (row p s) t=lastRow p n ∧ ¬check p s n t := by
  obtain ⟨n,t,l,d,e,f,g⟩ := later p s k
  exact ⟨n,t,l,d,e,f,g,fun a => h ((actual p s).mpr ⟨n,t,a,d,f,g⟩)⟩

end Rule30.Rotor.Front.Pair.Compass.Abacus
