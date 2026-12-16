import Rule30.CyclicScanHubCode
import Rule30.CyclicScanTempoTable

/-! One live bit selects between two packet dates. Seven arbitrary bits
beyond the lens are accounted for explicitly. All farther sites are free. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile
open Plan.Packed (pack pack_lt pack_bit)
set_option Elab.async false

def word (e : Bool) (u : Nat) := 4610+2^16*e.toNat+2^17*u
def drive (t : Nat) := Vote.evolve 4610 t%4
def bank (v : Bool) := 0x324b51+32*v.toNat
def west (b : Int) (v : Bool) := lay b 1 (bank v)
def prepare (b : Int) (v : Bool) : Row := fun i =>
  if i<b+16 then Restart.under drive (b+24) 8 (west b v) i
  else (4610:Nat).testBit (i-(b+16)).toNat

def tails : List Nat := [10,70,106,234]
structure Face (x : Row) (b : Int) (v a : Bool) : Prop where
  below : ∀ i<b+24, x i=west b v i
  above : ∃ u∈tails, Strip x (b+24) 8 (u+a.toNat)

abbrev Entry := Vote.Ready

theorem low (b : Int) (v : Bool) : prepare b v (b+32-1)=false := by
  rw [prepare,if_neg (by omega),show (b+32-1-(b+16)).toNat=15 by omega];decide

set_option maxHeartbeats 3500000 in
theorem checked : ∀ e : Bool, ∀ u : Fin 128,
    ((∀ t : Fin 8, Vote.evolve (word e u.val) t.val%4=drive t.val) ∧
      (tails.any fun a => Vote.evolve (word e u.val) 8%256==a+(!e).toNat)=true) := by
  decide +kernel

variable {x : Row} {b : Int} {e v a : Bool}

def suffix (x : Row) (b : Int) : Fin 128 :=
  ⟨pack (fun i => x (b+33+↑i)) 7,pack_lt _ _⟩

theorem Entry.strip (h : Entry x (b+32) (prepare b v) e) :
    Strip x (b+16) 24 (word e (suffix x b).val) := by
  have f (e : Bool) : 4610+2^16*e.toNat<2^17 := by cases e <;> decide
  intro i l
  rw [word,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (f e)]
  split
  next p =>
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : 4610<2^16)]
    by_cases k : i<15
    · rw [if_pos (by omega),h.1 _ (by omega),prepare,if_neg (by omega),
        show (b+16+↑i-(b+16)).toNat=i by omega]
    rcases show i=15 ∨ i=16 by omega with rfl|rfl
    · rw [show b+16+↑(15:Nat)=b+32-1 by omega,h.2.1,if_pos (by decide : 15<16)];decide
    rw [show b+16+↑(16:Nat)=b+32 by omega,h.2.2]
    cases e <;> decide
  simp only [suffix,pack_bit,decide_eq_true (show i-17<7 by omega),Bool.true_and,
    show b+33+↑(i-17:Nat)=b+16+↑i by omega]

theorem Entry.trace (h : Entry x (b+32) (prepare b v) e) (t : Nat) :
    Strip (Ruler.frame x t) (b+16) (24-2*t) (Vote.evolve (word e (suffix x b).val) t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.strip
  | succ t ih =>
    rw [show 24-2*(t+1)=24-2*t-2 by omega]
    exact ih.next

theorem Entry.both (h : Entry x (b+32) (prepare b v) e) :
    Face (run x 8) b v (!e) := by
  have c := checked e (suffix x b)
  constructor
  · apply Restart.realized (j:=b+24) (t:=0) (d:=8) (c:=drive)
    · intro i l
      rw [run,h.1 _ (by omega),prepare,if_pos (by omega)]
    intro t l
    rw [show b+24-↑(8:Nat)-↑(0:Nat)=b+16 by omega,Nat.zero_add]
    exact (h.trace t).trim (by omega) (c.1 ⟨t,l⟩)
  obtain ⟨u,g,z⟩ := List.any_eq_true.mp c.2
  have w := (h.trace 8).trim (m:=8) (by decide) (q:=u+(!e).toNat) (beq_iff_eq.mp z)
  refine ⟨u,g,?_⟩
  intro i l
  rw [show b+24+↑i=b+16+↑i+↑(8:Nat) by omega]
  exact w _ l

end Rule30.CyclicScan.Tempo
