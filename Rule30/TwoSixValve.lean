import Rule30.TwoSixRailPacked

/-!
A literal input for the base-six zero test in the moving single-marker
head. No residue is supplied. Every bit is a constant, an input bit
or a complemented input bit. The axis appears at exactly one position.
Rule 30 emits the selected zero predicate 77 ticks later.
-/
namespace Rule30.Two.Six.Valve
open Ray.Field (Board Calibrated)
open Packet (evolve)
open Ruler (frame)

def code (d : Nat) (x : Bool) :=
  65537+168*(d.testBit 0).toNat+53076*(d.testBit 1).toNat+
    12288*(!d.testBit 2).toNat+2*x.toNat

def zero (d : Nat) (x : Bool) := decide (d%(if x then 2 else 3)≠0)

private def phase (d : Nat) (x : Bool) :=
  (if x then [194,226,159,255,192,224] else [130,162,95,63,128,32])[d]?.getD 0

private theorem table : ∀ d : Fin 6, ∀ x : Bool,
    phase d.val x<256 ∧ evolve 65536 (phase d.val x)=code d.val x ∧
    (evolve (code d.val x) 77).testBit 0=zero d.val x := by decide +kernel

theorem computed {d : Nat} (g : d<6) (x : Bool) :
    (evolve (code d x) 77).testBit 0=zero d x := (table ⟨d,g⟩ x).2.2

def image (x : Row) := Plan.Packed.pack (fun i => x (-2+↑i)) 17

def Head (s : Board) := ∃ t, image s.row=evolve 65536 t

def seek (s : Board) (d : Nat) (x : Bool) :=
  Ray.Fast.scan (fun j => evolve (image s.row) j == code d x) 0 255

def arm (s : Board) (d : Nat) (x : Bool) := s.after (seek s d x)
def ticks (s : Board) (d : Nat) (x : Bool) := seek s d x+77
def reply (s : Board) (d : Nat) (x : Bool) := s.after (ticks s d x)

variable {s : Board} {d : Nat} {x : Bool}

theorem encoded (h : Calibrated s) (i : Nat) :
    (image s.row).testBit i=s.row (-2+↑i) := by
  rw [image,Plan.Packed.pack_bit]
  by_cases a : i<17
  · simp only [decide_eq_true a,Bool.true_and]
  rw [h.empty _ (by omega),Bool.and_false]

theorem shifted (h : Calibrated s) (t : Nat) :
    image (s.after t).row=evolve (image s.row) t := by
  apply Nat.eq_of_testBit_eq
  intro i
  have g : Packet.Has s.row (-2) (i+1+2*t) (image s.row) := fun j _ => encoded h j
  have u := g.after (m:=i+1) t (Nat.le_refl _) i (Nat.lt_succ_self _)
  rw [encoded (h.after _),u,show (-2:Int)+↑t+↑i= -2+↑i+↑t by omega]
  rfl

theorem add (u j k : Nat) : evolve (evolve u j) k=evolve u (j+k) := by
  induction j generalizing u with
  | zero => rw [evolve,Nat.zero_add]
  | succ j ih => rw [evolve,ih,Nat.succ_add,evolve]

theorem Head.after (h : Head s) (a : Calibrated s) (k : Nat) : Head (s.after k) := by
  obtain ⟨j,u⟩ := h
  exact ⟨j+k,by rw [shifted a,u,add]⟩

private theorem periodic (k : Nat) : evolve 65536 (k+256)=evolve 65536 k := by
  rw [Nat.add_comm,←add,show evolve 65536 256=65536 by decide +kernel]

private theorem reduce (k : Nat) : evolve 65536 k=evolve 65536 (k%256) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<256
    · rw [Nat.mod_eq_of_lt a]
    rw [Nat.mod_eq_sub_mod (by omega),←ih (k-256) (by omega)]
    have t := periodic (k-256)
    rw [Nat.sub_add_cancel (by omega)] at t
    exact t

theorem reached (h : Head s) (g : d<6) (x : Bool) :
    seek s d x<256 ∧ evolve (image s.row) (seek s d x)=code d x := by
  obtain ⟨k,u⟩ := h
  obtain ⟨lt,eq,_⟩ := table ⟨d,g⟩ x
  change phase d x<256 at lt
  let r := phase d x
  let j := if k%256≤r then r-k%256 else r+256-k%256
  have l : j<256 := by unfold j r;split <;> omega
  have v : evolve (image s.row) j=code d x := by
    rw [u,reduce,add]
    by_cases b : k%256≤r
    · rw [show k%256+j=r by unfold j;rw [if_pos b];omega]
      exact eq
    rw [show k%256+j=r+256 by unfold j;rw [if_neg b];omega,periodic]
    exact eq
  let f (i : Nat) := evolve (image s.row) i == code d x
  obtain ⟨b,a,c⟩ := Odometer.first_spec f 255
  rw [seek,Ray.Fast.scan_eq]
  refine ⟨Nat.lt_succ_of_le b,?_⟩
  apply beq_iff_eq.mp
  change f (Odometer.first f 255)=true
  by_cases q : j<Odometer.first f 255
  · have z : f j=false := a _ q
    simp [f,v] at z
  cases e : f (Odometer.first f 255) with
  | true => rfl
  | false =>
    have z := c e
    have y : Odometer.first f 255=j := by omega
    rw [y] at e
    simp [f,v] at e

theorem packet (h : Head s) (a : Calibrated s) (g : d<6) (x : Bool) :
    image (arm s d x).row=code d x := by rw [arm,shifted a,(reached h g x).2]

theorem output (h : Head s) (a : Calibrated s) (g : d<6) (x : Bool) :
    (reply s d x).row (-2)=zero d x := by
  have e : reply s d x=(arm s d x).after 77 := (Log.after_add ..).symm
  have v := encoded (a.after (ticks s d x)) 0
  rw [Int.natCast_zero,Int.add_zero] at v
  rw [←show (image (reply s d x).row).testBit 0=(reply s d x).row (-2) from v,
    e,shifted (show Calibrated (arm s d x) from a.after _),packet h a g]
  exact (table ⟨d,g⟩ x).2.2

end Rule30.Two.Six.Valve
