import Rule30.WatchHeadCanalRepetitionClock
import Rule30.WatchHeadCanalWitness

/-!
Vote by changing at most three cells of a completely periodic Canal.
The western neighbour sees one common pulse, even when the first
station sees different bits on the trailing side of the front.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
open Repetition (vote)

def sea (d : Int) (t : Nat) : Row := fun i => ground t ((d-i)%533).toNat

def change (x : Row) (d : Int) (a b c : Bool) : Row := fun i =>
  x i ^^ (if i=d+24 then a else if i=d+30 then b else if i=d+41 then c else false)

def row (d : Int) (a b c : Bool) := change (sea d 11) d a b c

def stock : Nat := 0xe2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f16
def word (a b c : Bool) : Nat :=
  stock ^^^ (a.toNat <<< 23) ^^^ (b.toNat <<< 29) ^^^ (c.toNat <<< 40)
def west (a b c : Bool) : Nat := 0xb43a3761b3 + 2^41 * word a b c

variable {d : Int} {a b c : Bool}
set_option maxRecDepth 6144
set_option maxHeartbeats 6000000

private theorem table : ∀ i : Fin 288,
    stock.testBit i.val = ground 11 (532-i.val) := by decide +kernel

theorem untouched (d : Int) : row d false false false=sea d 11 := by
  funext i
  simp [row,change]

theorem positions (d : Int) (a b c : Bool) :
    (row d a b c (d+24),row d a b c (d+30),row d a b c (d+41))=(!a,!b,c) := by
  have e : (ground 11 509,ground 11 503,ground 11 492)=(true,true,false) := by decide +kernel
  simp only [Prod.mk.injEq] at e
  simp [row,change,sea,e.1,e.2.1,e.2.2,show ((d-(d+24))%533).toNat=509 by omega,
    show ((d-(d+30))%533).toNat=503 by omega,show ((d-(d+41))%533).toNat=492 by omega]

private theorem test : ∀ a b c : Bool, (if vote a b c then
      inspect sends 285 12 (west a b c)
    else if a || b || c then inspect sleeps 277 11 (word a b c)
    else true)=true := by decide +kernel

theorem launch (d : Int) (h : vote a b c=true) :
    trace (lay (d-41) 12 (west a b c)) (d-41) 12 285 ∧
    Pulse (run (lay (d-41) 12 (west a b c)) 285) (d-41) := by
  have r := test a b c
  rw [if_pos h] at r
  exact signal r (d-41)

theorem lock (d : Int) (u : vote a b c=false) (v : (a || b || c)=true) :
    trace (lay d 11 (word a b c)) d 11 277 ∧
    Locked (run (lay d 11 (word a b c)) 277) d (11+277) := by
  have e := test a b c
  rw [u,if_neg (by decide),if_pos v] at e
  obtain ⟨h,y,q,g⟩ := inspected e d
  rw [sleeps,decide_eq_true_eq] at q
  refine ⟨h,h.2,y%2^11,q,?_⟩
  intro i l
  rw [g,upper,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem seaLower (d : Int) (t : Nat) : Lower (sea d t) d t := by
  intro i
  rw [sea,show ((d-(d-↑i))%533).toNat=i%533 by omega,period]

theorem shore (d : Int) (a b c : Bool) : Lower (row d a b c) d 11 := by
  intro i
  rw [row,change,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Bool.xor_false,seaLower]

private theorem digits : ∀ (i : Fin 288) (a b c : Bool),
    (stock.testBit i.val ^^ (if i.val=23 then a else if i.val=29 then b
    else if i.val=40 then c else false))=(word a b c).testBit i.val := by decide +kernel

theorem stand (d : Int) (a b c : Bool) (i : Int) (h : i ≤ d+288) :
    row d a b c i=lay d 11 (word a b c) i := by
  by_cases l : i≤d
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d-↑k := ⟨(d-i).toNat,by omega⟩
    rw [shore,lower]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d+1+↑k := ⟨(i-d-1).toNat,by omega⟩
  have m : k<288 := by omega
  rw [row,change,sea,upper,show ((d-(d+1+↑k))%533).toNat=532-k by omega,
    ←show stock.testBit k=ground 11 (532-k) from table ⟨k,m⟩]
  simp only [show d+1+↑k=d+24 ↔ k=23 by omega,show d+1+↑k=d+30 ↔ k=29 by omega,
    show d+1+↑k=d+41 ↔ k=40 by omega]
  exact digits ⟨k,m⟩ a b c

private theorem parts : ∀ (i : Fin 329) (a b c : Bool),
    (west a b c).testBit i.val =
      if i.val<41 then ground 11 (40-i.val) else (word a b c).testBit (i.val-41) := by
  decide +kernel

theorem station (d : Int) (a b c : Bool) (i : Int) (h : i ≤ d+288) :
    row d a b c i=lay (d-41) 12 (west a b c) i := by
  by_cases l : i≤d-41
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d-41-↑k := ⟨(d-41-i).toNat,by omega⟩
    rw [(shore d a b c).west,lower]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d-41+1+↑k := ⟨(i-d+40).toNat,by omega⟩
  have e : (west a b c).testBit k =
      if k<41 then ground 11 (40-k) else (word a b c).testBit (k-41) :=
    parts ⟨k,by omega⟩ a b c
  rw [upper,e]
  split
  · rw [show d-41+1+↑k=d-↑(40-k:Nat) by omega,shore]
  rw [stand d a b c _ h,show d-41+1+↑k=d+1+↑(k-41:Nat) by omega,upper]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
