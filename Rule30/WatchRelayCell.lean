import Rule30.WatchRelaySpeed

/-!
The accumulator is the input to another speed selection.
The controller prepends the cell !m and four zeros, then any
number of blocks from five upwards. Two surviving blocks encode
the AND of m with the old accumulator value.
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store
open Twelve.Quarter (Prefix)

def command (m : Bool) := 16*(!m).toNat
def unit (m : Bool) (w : Nat) := command m+64*w
def front (m q : Bool) := command m+64*(if q then 53 else 82)

variable {x w : Nat} {m q : Bool}

theorem unit_prefix (h : Held w q) (m : Bool) : unit m w%2^13=front m q := by
  have table : ∀ v∈zone, v%128=(if v.testBit 0 then 53 else 82) := by decide +kernel
  have b := table _ h.lock
  rw [←initial w 12 0 (by decide),h.value] at b
  rw [unit,front]
  cases m <;> simp [command] <;> omega

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8000 in
private theorem fast_table : ∀ m q : Bool, (m && q)=false →
    Short.check 6 20 (· == 0xc46b0) (bits (4*2)) ⟨43,[pack 2 (front m q)]⟩=true := by
  decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 11000 in
private theorem slow_table :
    Short.check 15 30 (· == pack 2 0) (bits (4*5)) ⟨88,[pack 5 (front true true)]⟩=true := by
  decide +kernel

private theorem prepped {n : Nat} (h : x%2^13=front m q) :
    pack n x%2^(13+15*n)=pack n (front m q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,pack,pack]
    exact Cover.match_start true ih

theorem fast (h : Held w q) (a : (m && q)=false) :
    Fast (arrival 2 (unit m w)) := by
  have e := prepped (n:=2) (unit_prefix h m)
  have z : Prefix.has ⟨43,[pack 2 (front m q)]⟩ (pack 2 (unit m w)) :=
    List.mem_singleton.mpr e
  exact beq_iff_eq.mp (Short.sound _ z (fast_table _ _ a)).2

theorem slow (h : Held w true) :
    Receiver (arrival 5 (unit true w)) false := by
  have e := prepped (n:=5) (unit_prefix h true)
  have z : Prefix.has ⟨88,[pack 5 (front true true)]⟩ (pack 5 (unit true w)) :=
    List.mem_singleton.mpr e
  have b : arrival 5 (unit true w)%2^30=pack 2 0 :=
    beq_iff_eq.mp (Short.sound _ z slow_table).2
  let r := arrival 5 (unit true w)
  refine ⟨r/2^30,?_⟩
  change r%2^30=block (block 0) at b
  change r=block (block (r/2^30))
  unfold block at *
  omega

theorem received (h : Held w q) (m : Bool) (d : Nat) :
    Receiver (arrival (d+5) (unit m w)) (!(q && m)) := by
  cases a : (m && q)
  · rw [Bool.and_comm q m,a,show d+5=2+(d+3) by omega,transfer]
    exact staying (q:=true) (fast h a) _
  rw [Bool.and_eq_true] at a
  obtain ⟨rfl,rfl⟩ := a
  rw [Nat.add_comm d 5,transfer]
  exact staying (q:=false) (slow h) _

theorem physical {x : Nat} (h : Receiver x q) :
    x.testBit 2=(!q) ∧ x.testBit 4=q ∧
    (if q then x%32768≠16332 else ∃ y,x=pack 2 y) := by
  cases q
  · obtain ⟨y,rfl⟩ := h
    have p : Match (pack 2 y) 16332 15 := Match.same (by
      change block (block y)%2^15=16332
      unfold block;omega)
    rw [p 2 (by decide),p 4 (by decide)]
    exact ⟨rfl,rfl,y,rfl⟩
  have p := Match.same (n:=20) h
  rw [p 2 (by decide),p 4 (by decide),if_pos rfl,show 32768=2^15 by decide,
    (p.restrict (show 15≤20 by decide)).clip]
  decide

end Rule30.Watched.Control.Fifteen.Relay
