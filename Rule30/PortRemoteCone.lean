import Rule30.PortRemotePacket

/-!
A right-moving NAND site and a left-moving pair of records.
Only the two facing ends and the blank interval between them are
specified. The rest of the row can be arbitrary.
-/
namespace Rule30.PortWrite.Remote
open Packet
open Plan.Packed (join)

def source (a b : Bool) : Nat :=
  0x154bb + ((0x23e + a.toNat + 256*b.toNat) <<< 17)

def records (c d : Bool) : Nat := 915 + 4*c.toNat + 8*d.toNat

/-- The two incoming data cells are at offsets 2 and 3 in this packet. -/
abbrev advance (x : Nat) := Wave.advance 46 x
abbrev incoming (x t : Nat) := Wave.incoming 46 x t

def meeting (a b c d : Bool) :=
  join 1 29 (source a b) (incoming (records c d) 128)

def address (a b : Bool) := !(a && b)
def answer (a b c d : Bool) := if address a b then c else d

structure Delay (n : Nat) : Prop where
  long : 8192 ≤ n
  clock : 8192 ∣ n

theorem positive_delay (k : Nat) : Delay (8192*(k+1)) :=
  ⟨by omega, Nat.dvd_mul_right _ _⟩

private theorem evolve_add (x t u : Nat) :
    evolve x (t+u) = evolve (evolve x t) u := by
  induction t generalizing x with
  | zero => simp [evolve]
  | succ t ih => rw [Nat.succ_add, evolve, evolve, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem right_period (a b : Bool) :
    evolve (source a b) 8192 = source a b := by
  cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem edit_period :
    let y := evolve (source false false) 14 ^^^ 2
    evolve y 8192 = y := by
  decide +kernel

private theorem left_period (c d : Bool) :
    incoming (records c d) 136 = incoming (records c d) 128 := by
  cases c <;> cases d <;> decide +kernel

variable {n : Nat} {x : Row} {a b c d : Bool}

theorem Delay.returns (hn : Delay n) {z : Nat} (period : evolve z 8192 = z) :
    evolve z n = z := by
  obtain ⟨k,rfl⟩ := hn.clock
  clear hn
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, evolve_add, ih, period]

theorem Delay.source_returns (hn : Delay n) (a b : Bool) (t : Nat) :
    evolve (evolve (source a b) t) n = evolve (source a b) t := by
  rw [← evolve_add,Nat.add_comm,evolve_add,hn.returns (right_period a b)]

theorem Delay.arrives (hn : Delay n) (c d : Bool) :
    incoming (records c d) n = incoming (records c d) 128 := by
  have mod8 : 8 ∣ n := Nat.dvd_trans (by decide : 8 ∣ 8192) hn.clock
  have h : 8192 ≤ n := hn.long
  obtain ⟨k,hk⟩ : ∃ k, n=128+8*k := ⟨(n-128)/8, by omega⟩
  rw [hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold incoming at ih ⊢
    rw [Nat.mul_succ, ← Nat.add_assoc, Wave.incoming_add, ih, ← Wave.incoming_add]
    exact left_period c d

theorem source_small (a b : Bool) : source a b < 2^29 := by
  cases a <;> cases b <;> decide

private theorem record_head (c d : Bool) : (records c d).testBit 0=true := by
  cases c <;> cases d <;> decide

theorem first_write (a b : Bool) :
    (evolve (source a b) 14).testBit 1 = address a b := by
  cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 5000 in
private theorem table (a b c d : Bool) :
    let y := evolve (meeting a b c d) 14
    y.testBit 1 = address a b ∧
    (evolve y 23).testBit 0 = answer a b c d := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
theorem edited_table (c d : Bool) :
    (evolve (evolve (meeting false false c d) 14 ^^^ 2) 23).testBit 0 = d := by
  decide +revert +kernel

abbrev Front (x : Row) (p : Int) (g w : Nat) := Wave.Front 46 x p g w

variable {p : Int} {g w : Nat}

theorem Front.next (h : Front x p (g+1) w) :
    Front (step x) (p-1) g (advance w) := Wave.Front.next h

theorem Front.after (h : Front x p g w) (t : Nat) (ht : t≤g) :
    Front (run x t) (p-t) (g-t) (incoming w t) := Wave.Front.after h t ht

/-- The 29 left cells, the gap, and the 46 right cells cover exactly
the initial cone for the answer at n+21 and tick n+37. -/
structure Layout (x : Row) (n : Nat) (a b c d : Bool) : Prop where
  launch : Has x (-16) (29+2*n) (source a b)
  data : Has x (2*n+13) 46 (records c d)

theorem Layout.front (h : Layout x n a b c d) :
    Front x (2*n+13) n (records c d) := by
  refine ⟨?_,h.data⟩
  intro i lo hi
  have e := h.launch (i+16).toNat (by omega)
  rw [show -16+↑(i+16).toNat=i by omega] at e
  exact e.symm.trans (Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (source_small a b) (Nat.pow_le_pow_right (by decide) (by omega))))

theorem Layout.trigger (h : Layout x n a b c d) (hn : Delay n) :
    (∀ t < n-8, run x t (n+21)=false) ∧ run x (n-8) (n+21)=true := by
  have l := hn.long
  constructor
  · intro t ht
    exact (h.front.after t (by omega)).gap _ (by omega) (by omega)
  have e := (h.front.after (n-8) (by omega)).word 0 (by decide)
  unfold incoming at e
  rw [Wave.incoming_head _ _ (by decide),record_head,show 2*(n:Int)+13-↑(n-8:Nat)+↑(0:Nat)=n+21 by omega] at e
  exact e.symm

theorem Layout.write (h : Layout x n a b c d) (hn : Delay n) :
    run x 14 (-1)=address a b := by
  have l := hn.long
  have e := h.launch.after (m:=2) 14 (by omega) 1 (by decide)
  exact e.symm.trans (first_write a b)

theorem Layout.meets (h : Layout x n a b c d) (hn : Delay n) :
    Has (run x n) (n-16) 75 (meeting a b c d) := by
  have u := h.launch.after (m:=29) n (by omega)
  rw [hn.returns (right_period a b), show -16+(n:Int)=n-16 by omega] at u
  have v := (h.front.after n (by omega)).word
  rw [hn.arrives,show 2*(n:Int)+13-↑n=n-16+↑(29:Nat) by omega] at v
  exact u.append v

theorem Layout.second (h : Layout x n a b c d) (hn : Delay n) :
    Has (run x (n+14)) (n-2) 47 (evolve (meeting a b c d) 14) := by
  rw [run_add,show (n:Int)-2=n-16+↑(14:Nat) by omega]
  exact (h.meets hn).after 14 (by decide)

theorem Layout.reuse (h : Layout x n a b c d) (hn : Delay n) :
    run x (n+14) (n-1)=address a b := by
  have e := h.second hn 1 (by decide)
  rw [show (n:Int)-2+↑(1:Nat)=n-1 by omega] at e
  exact e.symm.trans (table a b c d).1

theorem Layout.read (h : Layout x n a b c d) (hn : Delay n) :
    run x (n+37) (n+21)=answer a b c d := by
  have e := (h.second hn).after (m:=1) 23 (by decide) 0 (by decide)
  rw [← run_add,show n+14+23=n+37 by omega,
      show (n:Int)-2+↑(23:Nat)+↑(0:Nat)=n+21 by omega] at e
  exact e.symm.trans (table a b c d).2

theorem Delay.edit_returns (hn : Delay n) :
    let y := evolve (source false false) 14 ^^^ 2
    evolve y n=y := hn.returns edit_period

end Rule30.PortWrite.Remote
