import Rule30.Quad.FunnelWire

/-!
A fixed finite detector of the selector on every cycle. A 32-bit
window far enough inside the controller certifies phase regardless
of the changing input. The full detector is a consecutive word.
-/
namespace Rule30.Quad.Funnel
open Packet (Has evolve)
open Plan.Packed
open Radial (nor)

def stamp := 0x47520123
def mask := 0xffffffff

def matchesAt (u off : Nat) := ((u >>> off) &&& mask) == stamp

def scan : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, t, off, u => (matchesAt u off == (t==0)) &&
    scan n (t+1) (off-1) (update 1 u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem checked : scan 368 0 704 initialBits=true := by decide +kernel

private theorem scan_ok {n t off u : Nat} (h : scan n t off u=true)
    (i : Nat) (hi : i<n) : matchesAt (evolve u i) (off-i)=true ↔ t+i=0 := by
  induction i generalizing n t off u with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,Bool.and_eq_true,beq_iff_eq] at h
      rw [Nat.sub_zero,Nat.add_zero,evolve,h.1,beq_iff_eq]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,Bool.and_eq_true] at h
      rw [evolve,show off-(i+1)=off-1-i by omega,ih h.2 (by omega)]
      omega

set_option maxRecDepth 2500
set_option maxHeartbeats 3000000

def image (b : Bool) := join 1 400 (initialBits >>> 704) b.toNat

private def detector (n a : Nat) : Detector :=
  ⟨-399,List.ofFn (fun i : Fin (n+1) => a.testBit i.val),by simp⟩

def watch (b : Bool) := detector 400 (image b)

variable {x : Row} {b : Bool}

private theorem fires (n a : Nat) :
    (detector n a).fires x ↔ Has x (-399) (n+1) a := by
  constructor
  · intro h i hi
    have b := h ⟨i,by simp [detector,hi]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using b.symm
  intro h i
  have b := i.isLt
  simp only [detector,List.length_ofFn] at b
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using (h i.val b).symm

theorem triggered : (watch b).fires x ↔ Has x (-399) 401 (image b) :=
  fires 400 (image b)

theorem home (h : Ready x 0 1 0) (b : Bool) :
    (watch b).fires x ↔ x 1=b := by
  rw [triggered]
  have z := known.strip h
  have u : Has x (-399) 400 (initialBits >>> 704) := by
    intro i hi
    rw [Nat.testBit_shiftRight,z _ (by omega)]
    congr 1
    omega
  constructor
  · intro e
    have a := (Packet.Has.split (n:=400) (m:=1) e).2 0 (by decide)
    rw [show (-399:Int)+↑(400:Nat)+↑(0:Nat)=1 by decide] at a
    exact a.symm.trans (by cases b <;> decide)
  intro e
  apply u.append (m:=1) (b:=b.toNat)
  intro i hi
  rw [show i=0 by omega,show (-399:Int)+↑(400:Nat)+↑(0:Nat)=1 by decide,e]
  cases b <;> decide

private theorem stamp_bit (b : Bool) (i : Nat) (hi : i<32) :
    (image b).testBit i=stamp.testBit i := by
  have e := join_left (L:=1) (j:=0) (x:=initialBits >>> 704) (y:=b.toNat)
    (show 0<1 by decide) (show i<400 by omega)
  have a : ∀ j : Fin 32, (initialBits >>> 704).testBit j.val=stamp.testBit j.val :=
    by decide +kernel
  simp only [bit,Nat.one_mul,Nat.add_zero] at e
  exact e.trans (a ⟨_,hi⟩)

private theorem lock (h : Ready x 0 1 0) {t : Nat} (ht : t<368)
    (e : (watch b).fires (run x t)) : t=0 := by
  have z := (known.strip h).after (m:=704-t+32) t (by omega)
  have y : matchesAt (evolve initialBits t) (704-t)=true := by
    rw [matchesAt,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show mask=ones 32 by decide,ones_bit]
    by_cases small : i<32
    · rw [decide_eq_true small,Bool.and_true,Nat.testBit_shiftRight,z _ (by omega),
        ←stamp_bit b i small,(triggered.mp e) i (by omega)]
      congr 1
      omega
    rw [decide_eq_false small,Bool.and_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show stamp<2^32 by decide)
      (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))).symm
  have k := (scan_ok checked t ht).mp y
  omega

theorem one (h : Ready x 0 1 0) (b : Bool) (t : Nat) (ht : t<368) :
    (watch b).fires (run x t) ↔ t=0 ∧ run x t 1=b := by
  constructor
  · intro e
    have z := lock h ht e
    rw [z,run] at e ⊢
    exact ⟨rfl,(home h b).mp e⟩
  rintro ⟨rfl,u⟩
  exact (home h b).mpr u

theorem timed (h : Ready x 0 1 0) (b : Bool) (t : Nat) :
    (watch b).fires (run x t) ↔ t%368=0 ∧ run x t 1=b := by
  have z : Ready (run x (t/368*368)) 0 1 0 := by
    have u := h.all (t/368)
    rw [show origin 0 0 (t/368)=0 by simp [origin]] at u
    exact u
  have y := one z b (t%368) (by omega)
  rwa [←run_add,show t/368*368+t%368=t by omega] at y

end Rule30.Quad.Funnel
