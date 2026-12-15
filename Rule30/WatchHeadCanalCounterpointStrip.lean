import Rule30.WatchHeadCanalAnthemResult

/-! A checkpoint may be at any station. Match successive 41-cell
blocks using the known phase skew, then check a packet or a lock.
No restriction on the row above those sites enters the test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Packet

private def tile (t : Nat) :=
  match t%13 with
  | 0 => 0xf3f95bdee6
  | 1 => 0x11c0f48423a
  | 2 => 0x1a6117ce74a
  | 3 => 0xbb3b07397b
  | 4 => 0x189c989cf08
  | 5 => 0xde7ede719c
  | 6 => 0x14382439ae7
  | 7 => 0x164c7e4ea38
  | 8 => 0x13f683f2b4d
  | 9 => 0x1c12c41e974
  | 10 => 0x63e6e22f16
  | 11 => 0xb43a3761b3
  | _ => 0x1964b51329c

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem tileBit (t i : Nat) (l : i<41) :
    (tile t).testBit i=ground t (40-i) := by
  have h : ∀p : Fin 13,∀j : Fin 41,
      (tile p.val).testBit j.val=ground p.val (40-j.val) := by decide +kernel
  have e := h ⟨t%13,by omega⟩ ⟨i,l⟩
  simp only [tile,ground,field,Nat.mod_mod] at *
  exact e

def strip (z : Nat) : Nat → Nat → Bool
  | _,0 => true
  | t,j+1 => ((z >>> (41*j))%2^41==tile t) && strip z (t+1) j

variable {t s j z : Nat} {b : Int}

theorem medium (h : strip z s j=true) (p : t%13=(s+j)%13) :
    Lower (lay b t z) (b+41*↑j) s := by
  induction j generalizing s with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact (lower b t z).phase p
  | succ j ih =>
    rw [strip,Bool.and_eq_true,beq_iff_eq] at h
    intro i
    by_cases a : 41≤i
    · have e := ih h.2 (by omega)
      rw [show b+41*↑(j+1:Nat)-↑i=b+41*↑j-↑(i-41:Nat) by omega,e]
      rw [ground,ground,show i=i-41+41 by omega,
        show i-41+41-41=i-41 by omega,skew]
    rw [show b+41*↑(j+1:Nat)-↑i=b+1+↑(41*j+(40-i):Nat) by omega,upper]
    have e := tileBit s (40-i) (by omega)
    rw [←h.1,Nat.testBit_mod_two_pow,decide_eq_true (by omega : 40-i<41),
      Bool.true_and,Nat.testBit_shiftRight,show 40-(40-i)=i by omega] at e
    exact e

def packet (j t z : Nat) :=
  (t%13==(11+j)%13) && strip z 11 j && ((z >>> (41*j))%65536==0xadb)

def sealed (j t z : Nat) :=
  (t%13==j%13) && strip z 0 j && decide ((z >>> (41*j))%2048∈safe 0)

theorem ready (h : packet j t z=true) (b : Int) :
    Pulse (lay b t z) (b+41*↑j) := by
  simp only [packet,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨medium h.1.2 h.1.1,?_⟩
  intro i l
  have e : (z >>> (41*j))%2^16=0xadb := h.2
  rw [show b+41*↑j+1+↑i=b+1+↑(41*j+i:Nat) by omega,upper,←e,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight]

theorem closed (h : sealed j t z=true) (b : Int) :
    Locked (lay b t z) (b+41*↑j) 0 := by
  simp only [sealed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨medium h.1.2 (by rw [Nat.zero_add];exact h.1.1),_,h.2,?_⟩
  intro i l
  rw [show b+41*↑j+1+↑i=b+1+↑(41*j+i:Nat) by omega,upper,
    show (2048:Nat)=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,
    Bool.true_and,Nat.testBit_shiftRight]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
