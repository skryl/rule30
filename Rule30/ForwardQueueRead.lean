import Rule30.ForwardQueueTap

/-!
Two fixed-site dates per symbol. Both dates depend only on the
program, site and head address. The sign on each sample is looked
up by the depth and a residue of the elapsed strobe count. The same
read works on every later launch, including generated symbols.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (Panel panel code install launch skip limit)
open Pulse (Word)
open CTS (Program)

/-- Program-dependent constants. Only a finite prefix is used in a
bounded trial. The unbounded sign table is a resource of the observer. -/
structure Wiring where
  tick : Nat → Nat
  sign : Nat → Nat → Bool
  size : Nat
  table : Nat → Nat × Nat

def wire (p : Program) (site : Int) : Wiring where
  tick := date (panel p) site
  sign := calibration (panel p) site
  size := p.size
  table := fun j => ((p.rules (Queue.phase p j)).length,
    Queue.fetch p.size (Queue.data p) j)

def Wiring.bit (r : Wiring) (y : Sensor) (e j : Nat) :=
  y (r.tick j) ^^ r.sign (e%2^(j+1)) j

def Wiring.peek (r : Wiring) (y : Sensor) (e j : Nat) : Option Bool :=
  let u := e+2^j
  if r.bit y u (j+1) then
    if r.bit y (u+2^(j+1)) (j+2) then none else some false
  else some true

def capture (p : Program) (site : Int) (w : Word) :=
  column ((code p).row w) site

def live (p : Program) (site : Int) := (panel p).tap 0≤site

theorem atZero (p : Program) : live p 0 := Int.le_of_lt (clearance p 0)

variable {p : Program} {site : Int} {e j : Nat} {w v : Word}

theorem bit (h : live p site) (a : 2^j ∣ launch 0 w+e) :
    (wire p site).bit (capture p site w) e j =
      (panel p).stream (launch 0 w+e) ((panel p).tap j) := by
  have u := transport (bound h j) a
  rw [Wiring.bit,capture,encoded]
  simpa only [wire,sample,calibration,opposite,Nat.mod_mod] using u

theorem peek (h : live p site) (a : launch 0 w+e=launch j v) :
    (wire p site).peek (capture p site w) e j=v.head? := by
  let q := panel p
  rw [Wiring.peek]
  cases v with
  | nil =>
    have x : launch 0 w+(e+2^j)=2^(j+1) := by
      rw [←Nat.add_assoc,a,Queue.vacant,Queue.repeated]
    have y : launch 0 w+(e+2^j+2^(j+1))=2^(j+2) := by
      rw [←Nat.add_assoc,x,Queue.repeated]
    have m : 2^(j+1) ∣ launch 0 w+(e+2^j) := by rw [x];exact Nat.dvd_refl _
    have n : 2^(j+2) ∣ launch 0 w+(e+2^j+2^(j+1)) := by rw [y];exact Nat.dvd_refl _
    rw [bit h m,x,bit h n,y,
      ←Queue.vacant (j+1),←Queue.vacant (j+2)]
    rw [show q.stream (launch (j+1) []) (q.tap (j+1))=true from (q.touched _ _).2,
      show q.stream (launch (j+2) []) (q.tap (j+2))=true from (q.touched _ _).2]
    rfl
  | cons b v =>
    have u : launch 0 w+(e+skip j b)=launch (j+3) v := by
      rw [←Nat.add_assoc,a,Queue.pop]
    have z := Queue.aligned (j+3) v
    cases b with
    | true =>
      change launch 0 w+(e+2^j)=launch (j+3) v at u
      have m := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+1≤j+3)) z
      rw [←u] at m
      rw [bit h m,u,show q.stream (launch (j+3) v) (q.tap (j+1))=false from
        (q.nextRay j v).1]
      rfl
    | false =>
      have x : launch 0 w+(e+2^j)=2^(j+1)*(2*(1+2*Queue.body v)+1) := by
        rw [←Nat.add_assoc,a,Queue.pause]
      have m : 2^(j+1) ∣ launch 0 w+(e+2^j) := ⟨_,x⟩
      have y : launch 0 w+(e+2^j+2^(j+1))=launch (j+3) v := by
        rw [Nat.add_assoc e];exact u
      have n := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+2≤j+3)) z
      rw [←y] at n
      rw [bit h m,x,bit h n,y,show q.stream (2^(j+1)*(2*(1+2*Queue.body v)+1))
        (q.tap (j+1))=true from (q.tagged ..).2,
        show q.stream (launch (j+3) v) (q.tap (j+2))=false from (q.nextRay j v).2]
      rfl

theorem physicalPop (h : live p site) (a : launch 0 w+e=launch j v) :
    let q := panel p
    let x := q.after ((code p).row w) e
    let b := (wire p site).peek (capture p site w) e j
    q.Pop x j b (skip j (b.getD false)) := by
  dsimp only
  rw [peek h a,encoded,Queue.Panel.clock,a]
  cases v with
  | nil => exact (panel p).endMark _
  | cons b v => exact (panel p).symbol ..

theorem chronological (h : live p site) (i j : Nat) (a : i<j) :
    (wire p site).tick i < (wire p site).tick j := order (bound h i) a

/-- A first pass measures the initial end using only stationary
samples. The trial bound is in numbers of read addresses. -/
def Wiring.scan (r : Wiring) (y : Sensor) : Nat → Nat → Nat → Option Nat
  | 0, e, j => if (r.peek y e j).isNone then some j else none
  | n+1, e, j =>
    match r.peek y e j with
    | none => some j
    | some b => r.scan y n (e+skip j b) (j+3)

theorem scan (h : live p site) (a : launch 0 w+e=launch j v) (n : Nat) :
    (wire p site).scan (capture p site w) n e j =
      if v.length≤n then some (limit j v) else none := by
  induction n generalizing e j v with
  | zero =>
    rw [Wiring.scan,peek h a]
    cases v <;> simp [limit]
  | succ n ih =>
    rw [Wiring.scan,peek h a]
    cases v with
    | nil => simp [limit]
    | cons b v =>
      have z : launch 0 w+(e+skip j b)=launch (j+3) v := by
        rw [←Nat.add_assoc,a,Queue.pop]
      simp only [List.head?_cons,ih z,List.length_cons,Nat.succ_le_succ_iff,Queue.consLimit]

end Rule30.ForwardQueue
