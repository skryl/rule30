import Rule30.Quad.ShuttleLiteral

/-!
A fixed finite detector of the selector on every cycle. A 32-bit
window far enough inside the controller certifies phase regardless
of the changing input. The full detector is a consecutive word.
-/
namespace Rule30.Quad.Shuttle.Mux
open Packet (Has evolve)
open Plan.Packed
open Radial (nor)

def stamp := 0x21cd776c
def mask := 0xffffffff

def matchesAt (u off : Nat) := ((u >>> off) &&& mask) == stamp

def scan : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, t, off, u => (matchesAt u off == (t==811)) &&
    scan n (t+1) (off-1) (update 1 u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem checked : scan 2270 0 4507 initialBits=true := by decide +kernel

private theorem scan_ok {n t off u : Nat} (h : scan n t off u=true)
    (i : Nat) (hi : i<n) : matchesAt (evolve u i) (off-i)=true ↔ t+i=811 := by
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

def image (b : Bool) := join 1 2303 (secondBits >>> 2237) b.toNat

private def detector (n a : Nat) : Detector :=
  ⟨-2302,List.ofFn (fun i : Fin (n+1) => a.testBit i.val),by simp⟩

def watch (b : Bool) := detector 2303 (image b)

variable {x : Row} {b : Bool}

private theorem fires (n a : Nat) :
    (detector n a).fires x ↔ Has x (-2302) (n+1) a := by
  constructor
  · intro h i hi
    have b := h ⟨i,by simp [detector,hi]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using b.symm
  intro h i
  have b := i.isLt
  simp only [detector,List.length_ofFn] at b
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using (h i.val b).symm

theorem triggered : (watch b).fires x ↔ Has x (-2302) 2304 (image b) :=
  fires 2303 (image b)

theorem home (h : Ready x 0 far near 0) (b : Bool) :
    (watch b).fires x ↔ x 1=b := by
  rw [triggered]
  have z := secondary.strip h
  have u : Has x (-2302) 2303 (secondBits >>> 2237) := by
    intro i hi
    rw [Nat.testBit_shiftRight,z _ (by omega)]
    congr 1
    omega
  constructor
  · intro e
    have a := (Packet.Has.split (n:=2303) (m:=1) e).2 0 (by decide)
    rw [show (-2302:Int)+↑(2303:Nat)+↑(0:Nat)=1 by decide] at a
    exact a.symm.trans (by cases b <;> decide)
  intro e
  apply u.append (m:=1) (b:=b.toNat)
  intro i hi
  rw [show i=0 by omega,show (-2302:Int)+↑(2303:Nat)+↑(0:Nat)=1 by decide,e]
  cases b <;> decide

private theorem stamp_bit (b : Bool) (i : Nat) (hi : i<32) :
    (image b).testBit i=stamp.testBit i := by
  have e := join_left (L:=1) (j:=0) (x:=secondBits >>> 2237) (y:=b.toNat)
    (show 0<1 by decide) (show i<2303 by omega)
  have a : ∀ j : Fin 32, (secondBits >>> 2237).testBit j.val=stamp.testBit j.val :=
    by decide +kernel
  simp only [bit,Nat.one_mul,Nat.add_zero] at e
  exact e.trans (a ⟨_,hi⟩)

private theorem lock (h : Ready x 0 near far 0) {t : Nat} (ht : t<2270)
    (e : (watch b).fires (run x t)) : t=811 := by
  have z := (primary.strip h).after (m:=4507-t+32) t (by omega)
  have y : matchesAt (evolve initialBits t) (4507-t)=true := by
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

def result (x : Row) := nor (x 1) (operand x 0 near 0)

theorem one (h : Ready x 0 near far 0) (b : Bool) (t : Nat) (ht : t<2270) :
    (watch b).fires (run x t) ↔ t=811 ∧ result x=b := by
  have r : Ready (run x 811) 0 far near 0 := h.commit.1
  have z : run x 811 1=result x := h.commit.2
  constructor
  · intro e
    have t0 := lock h ht e
    rw [t0] at e
    exact ⟨t0,z.symm.trans ((home r b).mp e)⟩
  rintro ⟨rfl,u⟩
  exact (home r b).mpr (z.trans u)

theorem timed (h : Ready x 0 near far 0) (b : Bool) (t : Nat) :
    (watch b).fires (run x t) ↔
      ∃ k, t=k*2270+811 ∧ result (run x (k*2270))=b := by
  have z : Ready (run x (t/2270*2270)) 0 near far 0 := by
    have u := h.all (t/2270)
    rw [show origin 0 0 (t/2270)=0 by simp [origin]] at u
    exact u
  have y := one z b (t%2270) (by omega)
  rw [←run_add,show t/2270*2270+t%2270=t by omega] at y
  rw [y]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨t/2270,by omega,f⟩
  rintro ⟨k,e,f⟩
  rw [show t/2270=k by omega]
  exact ⟨by omega,f⟩

theorem first (p q a b c : Bool) (t : Nat) (ht : t<2270) :
    (watch c).fires (run (start p q a b) t) ↔ t=811 ∧ nor p q=c := by
  have h := launch p q a b
  have z : run (start p q a b) 811 1=result (start p q a b) := h.control.commit.2
  rw [one h.control c t ht,←z,h.returned]

end Rule30.Quad.Shuttle.Mux
