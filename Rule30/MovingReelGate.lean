import Rule30.Packet

/-! One canonical seven-site Rule 110 gate, with the program
immediately to its west. The exterior is unrestricted. -/
namespace Rule30.MovingReel
open Packet Plan.Packed

def rule (a b c : Bool) : Bool :=
  (110:Nat).testBit (4*a.toNat+2*b.toNat+c.toNat)

def data (a b c : Bool) := 64*a.toNat+8*b.toNat+c.toNat

def cmd (s : Bool) := 7234849 ^^^ s.toNat

def gate (a b c s : Bool) := join 1 24 (cmd s) (data a b c)

theorem extra {x : Row} {d : Int} {w z : Nat} (h : Has x d w z) (n : Nat) :
    ∃ b : Fin (2^n), Has x d (w+n) (join 1 w z b.val) := by
  let f (i : Nat) := x (d+↑w+i)
  refine ⟨⟨pack f n,pack_lt f n⟩,h.append ?_⟩
  intro i l
  simp [pack_bit,l,f]

set_option maxHeartbeats 4000000 in
private theorem read : ∀ a b c s : Bool, ∀ q : Fin 16,
    (evolve (join 1 31 (gate a b c s) q.val) 11).testBit 12=rule a b c :=
  by decide +kernel

theorem emit {a b c s : Bool} {x : Row} {d : Int} (h : Has x d 31 (gate a b c s)) :
    run x 11 (d+23)=rule a b c := by
  obtain ⟨q,r⟩ := extra h 4
  have v := r.after (m:=13) 11 (by decide) 12 (by decide)
  rw [show d+↑(11:Nat)+↑(12:Nat)=d+23 by omega] at v
  exact v.symm.trans (read a b c s q)

set_option maxHeartbeats 8000000 in
private theorem nextCheck : ∀ a b c s : Bool, ∀ q : Fin 64,
    agree 7 (evolve (join 1 31 (gate a b c s) q.val) 15) (data b c s)=true :=
  by decide +kernel

theorem shift {a b c s : Bool} {x : Row} {d : Int} (h : Has x d 31 (gate a b c s)) :
    Has (run x 15) (d+15) 7 (data b c s) := by
  obtain ⟨q,r⟩ := extra h 6
  exact (r.after (m:=7) 15 (by decide)).replace (by decide) (nextCheck a b c s q)

end Rule30.MovingReel
