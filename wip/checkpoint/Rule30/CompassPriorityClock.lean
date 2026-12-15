import Rule30.CompassTravel

/-!
A station on the 101-cell stock. A 10 followed by another 0 at
lag ten is forbidden on the stock, including across periods.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Priority
open Ruler

def matchAt (x : Row) (t : Nat) :=
  run x t 0=true ∧ run x (t+1) 0=false ∧ run x (t+10) 0=false

def heard (x : Row) := ∃ t, matchAt x t

def First (x : Row) (t : Nat) := matchAt x t ∧ ∀ u<t, ¬matchAt x u

def Quiet (x : Row) (n : Nat) := ∀ u<n, run x u 0=stock u (-↑u)

variable {x : Row} {s t u n : Nat} {j : Int}

theorem clock (a k : Nat) : frame (stock a) k=stock (a+k) := by
  induction k with
  | zero => rw [origin,Nat.add_zero]
  | succ k ih =>
    funext i
    rw [Ruler.add,ih,Rotor.tick,←Nat.add_assoc,stock.next]

theorem physical (x : Row) (t u : Nat) :
    run x (t+u) 0=run (frame x t) u (-↑t) := by
  have h := congrFun (Ruler.add x t u) (-↑(t+u:Nat))
  rwa [frame,show -(↑(t+u:Nat):Int)+↑(t+u:Nat)=0 by omega,frame,show -(↑(t+u:Nat):Int)+↑u= -↑t by omega] at h

theorem reference (s t : Nat) (i : Int) :
    run (stock s) t i=stock (s+t) (i-↑t) := by
  rw [←clock,frame,Int.sub_add_cancel]

theorem clear (a : ∀ i<j, x i=stock 0 i) (u : Nat) (hi : (u:Int)<j) :
    run x u 0=stock u (-↑u) := by
  rw [show stock u (-↑u)=run (stock 0) u 0 by rw [reference,Nat.zero_add,Int.zero_sub]]
  exact light_cone (fun i _ lo => a i (by omega))

theorem silent (a : ∀ t, run x t 0=stock t (-↑t)) : ¬heard x := by
  rintro ⟨u,p,q,r⟩
  rw [a] at p q r
  rw [show -(↑(u+1:Nat):Int)= -↑u-1 by omega,stock.next,
    show -(↑u:Int)-1+1= -↑u by omega,p,Bool.true_or] at q
  have eq : stock (u+10) (-↑(u+10:Nat))=stock u (-↑u-1) := by
    unfold stock
    apply bit.same
    omega
  rw [eq] at r
  simp [r] at q

theorem Quiet.early (a : Quiet x n) (lt : u+10<n) : ¬matchAt x u := by
  have same (v : Nat) (h : v<n) : run x v 0=run (stock 0) v 0 := by
    rw [a v h,reference,Nat.zero_add,Int.zero_sub]
  have no : ¬heard (stock 0) :=
    silent (fun i => by rw [reference,Nat.zero_add,Int.zero_sub])
  intro h
  unfold matchAt at h
  rw [same _ (by omega),same _ (by omega),same _ lt] at h
  exact no ⟨u,h⟩

theorem east (h : Lane .right (frame x t) t j) (safe : 10≤j+↑t)
    (a : Quiet x t) : ¬heard x := by
  apply silent
  intro v
  by_cases lt : v<t
  · exact a _ lt
  let k := (v-t)/10
  let u := (v-t)%10
  have e : v=t+10*k+u := by unfold u k;omega
  have q := (h.right k).1
  rw [e,physical]
  have e' : stock (t+10*k+u) (-↑(t+10*k+u:Nat))=
      run (stock (t+10*k)) u (-↑(t+10*k:Nat)) := by
    rw [reference,show -(↑(t+10*k:Nat):Int)-↑u= -↑(t+10*k+u:Nat) by omega]
  rw [e']
  apply light_cone
  intro i _ hi
  rw [Ruler.add]
  exact q.early _ (by unfold u at hi;omega)

end Rule30.Rotor.Front.Pair.Compass.Priority
