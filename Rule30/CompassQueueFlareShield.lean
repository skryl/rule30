import Rule30.CompassQueueFlareWave

/-! With a high terminal, a nine-bit invariant protects the left
exterior forever. Bits beyond the terminal are unconstrained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)

def gate (n : Nat) : Int := 6+13*↑n
def terminal (n : Nat) := gate n+7

def Socket (x : Row) (n : Nat) :=
  Base x (gate n) 18 ∧ word x (gate n) 7=48

def cap (b : Bool) := 48+128*b.toNat

variable {x : Row} {n : Nat}

theorem Socket.read (h : Socket x n) :
    word x (gate n) 8=cap (x (terminal n)) := by
  have e : word x (gate n) 8%128=48 :=
    (crop x (gate n) 7).trans h.2
  have z : (word x (gate n) 8).testBit 7=x (terminal n) :=
    word_bit _ _ (by decide)
  have u : ∀ i : Fin 256,i.val%128=48 → i.val=cap (i.val.testBit 7) := by
    decide +kernel
  rw [←z]
  exact u ⟨word x (gate n) 8,short x (gate n) 8⟩ e

/-- Reachable nine-bit words at each phase of the stationary boundary. -/
def shield : Nat → Nat
  | 0 => 0x100000000000000011000000000010001000000000000000100000000000100000000000000000001100000000000000100000000000000010000000000010
  | 1 => 0x8000000000000002808000000000000080000000000000008080000000000000008000000000000280000000000000008000000000000000808000
  | 2 => 0x28000000200000002000000020000000200000002000000020000000200000002800000020000000000000000000000020000000200000002000000020000
  | 3 => 0x40000000400000004000000000000000400000004000001040000000400000004000000000000000400000000000000040000000400000104000000
  | 4 => 0x20400000004000000040000000000000200000000040000000400000004000000040000000400000000000000040000020000000004000000040000000400
  | 5 => 0x4000400040000000000000004000000040004000000000000000400040000000400000004000000000004000400000004000400000000000000040004000000
  | 6 => 0x400000000000000040000000400000004000000040000000400000004000000040000000000000004000000040000000400000004000000040000000400
  | 7 => 0x8000800080000000000080008000000080008000000000000000800080000000800000008000000000008000000000000000800000000000000080008000000
  | 8 => 0x200000000000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200
  | 9 => 0x40004000000000000000400040000000400040000000000000004000400000004000000000000000000040000000000000004000000000000000400040000000
  | 10 => 0x8000000000000000800000000000000080000000000000008000000080000000800000000000000080000000000000008000000000000000800000008
  | _ => 0

open Center.Masks (pre pre_bit full zeroes full_bit zeroes_bit)

def admissible (n : Nat) (p : Int) :=
  if bit (p-1) then full n else
  if bit p then full n ^^^ zeroes n 0 else zeroes n 0

abbrev Fixed (n : Nat) (p : Int) (y z : Nat) :=
  (y &&& (admissible n p &&& Center.Masks.pre n (bit (p-1)) z))=y

private theorem accepts (n : Nat) (p : Int) (v : Nat) (hn : 0<n)
    (h : (admissible n p).testBit (v%2^n)=true) :
    bit (p-1)=true ∨ v.testBit 0=bit p := by
  by_cases g : bit (p-1)=true
  · exact .inl g
  right
  have k := Nat.mod_lt v (Nat.two_pow_pos n)
  rw [admissible,if_neg g] at h
  have e : (v%2^n).testBit 0=v.testBit 0 := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hn,Bool.true_and]
  cases a : bit p <;> cases b : v.testBit 0 <;>
    simp only [a,Nat.testBit_xor,full_bit,k,zeroes_bit hn k,e,b,if_true,
      Bool.false_eq_true,if_false,decide_true,Bool.not_true,Bool.not_false,
      Bool.true_xor,Bool.false_xor] at h ⊢ <;> simp_all

theorem fixed {p : Int} {w y z : Nat} (hw : 0<w) (c : Fixed w p y z) :
    Valid p false w y z := by
  intro v h
  have g := congrArg (fun r => Nat.testBit r (v.val%2^w)) c
  dsimp only at g
  rw [Nat.testBit_and,Nat.testBit_and,h,Bool.true_and,Bool.and_eq_true] at g
  exact ⟨.inr (accepts _ _ _ hw g.1),pre_bit _ _ v.isLt g.2⟩

set_option maxHeartbeats 2000000 in
private theorem compact : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +kernel

private theorem safe (t : Fin 11) :
    Valid (18+39*↑t.val) false 9 (shield t.val) (shield ((t.val+1)%11)) :=
  fixed (by decide) (compact t)

theorem Socket.protected (h : Socket x n) (b : x (terminal n)=true) (t : Nat) :
    Band (run x t) (gate n) (18+39*↑(t%11)) 9 (shield (t%11)) := by
  induction t with
  | zero =>
    have g : ∀ v : Fin 512,v.val%256=cap true → (shield 0).testBit v.val=true := by
      decide +kernel
    have e := h.read
    rw [b] at e
    have u : word x (gate n) 9%256=cap true := (crop x (gate n) 8).trans e
    exact ⟨h.1,g ⟨word x (gate n) 9,short x (gate n) 9⟩ u⟩
  | succ t ih =>
    have z := ih.next (safe ⟨t%11,by omega⟩)
    dsimp only at z
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (t%11+1)%11=(t+1)%11 by omega] at z
    apply z.phase
    omega

theorem Socket.silent (h : Socket x n) (b : x (terminal n)=true) : ¬rings x := by
  rintro ⟨t,r⟩
  exact (h.protected b t).1.quiet (by unfold gate;omega) (by unfold gate;omega) r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
