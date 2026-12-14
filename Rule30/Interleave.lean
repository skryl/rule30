import Rule30.Coupled

namespace Rule30.CoupledCPU
namespace Interleave

/-- The low bits are at offsets 5 and 4. The high bits are at 2 and 0. -/
def weave (s : State) : State := ((s.1.1,s.2.1),(s.1.2,s.2.2))

@[simp] theorem involution (s : State) : weave (weave s) = s := rfl

def next (op : Op) (s : State) := weave (tick op (weave s))
def pace (op : Op) (s : State) (n : Nat) := weave (iterate op (weave s) n)
def Seen (x : Row) (o : Int) (op : Op) (s : State) := Placed x o op (weave s)
def read (x : Row) (o : Int) : State := ((x (o+5),x (o+2)),(x (o+4),x o))
def patch (op : Op) (s : State) := seed op (weave s)

variable {x : Row} {o : Int} {op : Op} {s : State}

theorem placed (op : Op) (s : State) : Seen (patch op s) 0 op s := prepared op (weave s)

theorem Seen.report (h : Seen x o op s) : read x o = s := by
  unfold read
  have q := h 0
  simp only [Int.natCast_zero, Int.add_zero] at q
  rw [q]
  change ((x (o+↑(5:Nat)),x (o+↑(2:Nat))),(x (o+↑(4:Nat)),_)) = _
  rw [h 5,h 2,h 4]
  rfl

theorem Seen.once (h : Seen x o op s) :
    Seen (run x 1024) (o+1024) op (next op s) := Placed.once h

theorem Seen.forever (h : Seen x o op s) (n : Nat) :
    Seen (run x (1024*n)) (o+↑(1024*n)) op (pace op s n) :=
  Placed.forever h n

theorem programmed (g : Bool → Bool → Bool) (h : Register → Bool → Bool) (x y : Register) :
    next (compile (fun q => g q.1 q.2) (fun q b => h (q.1,b) q.2)) (x,y) =
      ((!x.1,x.2 ^^ g x.1 y.1),(y.1 ^^ (!x.1), y.2 ^^ h x y.1)) := by
  unfold next
  rw [show weave (x,y) = ((x.1,y.1),(x.2,y.2)) by rfl, compiled]
  rfl

def control : Op := 0x49e

/-- The same two ordinary binary numbers determine both branches. -/
theorem branches (x y : Register) :
    let z := next control (x,y)
    value z.1 =
      (if value x % 2 = 0 ∧ value y % 2 = 1 then (value x+3)%4 else (value x+1)%4) ∧
    value z.2 =
      (if value x=0 then (value y+3)%4 else if value x=1 then (4-value y)%4
       else if value x=2 then (value y+1)%4 else value y) := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩; decide +revert +kernel

@[simp] theorem pace_zero (op : Op) (s : State) : pace op s 0 = s := rfl
theorem pace_succ (op : Op) (s : State) (n : Nat) :
    pace op s (n+1) = next op (pace op s n) := rfl

theorem pace_add (op : Op) (s : State) (n m : Nat) :
    pace op s (n+m) = pace op (pace op s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,pace_succ,ih,pace_succ]

theorem cycle (s : State) (k : Nat) : pace control s (16*k) = s := by
  have one (q : State) : pace control q 16 = q := by
    rcases q with ⟨⟨a,b⟩,c,d⟩; decide +revert +kernel
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,pace_add,ih,one]

def pair (a b : Nat) : State := (parse a,parse b)

private theorem visits (q : State) :
    ∃ k : Fin 16, pace control (pair 0 0) k.val = q := by
  let i (t : State) := ((0x5a167438d29efcb0 : Nat) >>> (4*lane t)) % 16
  refine ⟨⟨i q,Nat.mod_lt _ (by decide)⟩,?_⟩
  rcases q with ⟨⟨a,b⟩,c,d⟩; dsimp only [i]; decide +revert +kernel

theorem all_pairs (q : State) :
    ∃ j : Fin 16, ∀ k : Nat,
      let t := 1024*(16*k+j.val)
      Seen (run (patch control (pair 0 0)) t) t control q := by
  obtain ⟨j,hj⟩ := visits q
  refine ⟨j,fun k => ?_⟩
  have a := (placed control (pair 0 0)).forever (16*k+j.val)
  rw [pace_add,cycle,hj,Int.zero_add] at a
  exact a

/-- Change a single physical site, leaving even the discarded area intact. -/
def toggle (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem Seen.flipY (a : Seen x o op s) :
    Seen (toggle x (o+4)) o op (s.1,(!s.2.1,s.2.2)) := by
  intro i
  unfold toggle
  rw [a i]
  match i with
  | 0 => simp [layout,weave,show o ≠ o+4 by omega]
  | 1 => simp [layout,weave,show o+1 ≠ o+4 by omega]
  | 2 => simp [layout,weave,show o+2 ≠ o+4 by omega]
  | 3 => simp [layout,weave,show o+3 ≠ o+4 by omega]
  | 4 => simp [layout,weave]
  | 5 => simp [layout,weave,show o+5 ≠ o+4 by omega]
  | a+6 => simp [layout,weave,show o+(↑a+6) ≠ o+4 by omega]

theorem Seen.flipX (a : Seen x o op s) :
    Seen (toggle x (o+2)) o op ((s.1.1,!s.1.2),s.2) := Placed.flip a

def after (x : Row) (o : Int) (n : Nat) :=
  read (run x (1024*n)) (o+↑(1024*n))

theorem Seen.after (a : Seen x o control s) (k j : Nat) :
    Interleave.after x o (16*k+j) = pace control s j := by
  have h := (a.forever (16*k+j)).report
  rw [pace_add,cycle] at h
  exact h

/-- Begin at the output of the zero-selected decrement. Changing just
the new low bit of Y leaves X unchanged for one more round, then changes
its direction. In a separate comparison, changing just the new high bit
of X at that intermediate round switches Y from increment to decrement.
Both comparisons recur in every group of 16 rounds. -/
theorem response (a : Seen x o control (next control (pair 0 0))) (k : Nat) :
    let y := toggle x (o+4)
    let z := toggle (run x 1024) (o+1024+2)
    after x o (16*k+1) = pair 2 1 ∧ after y o (16*k+1) = pair 2 2 ∧
    after x o (16*k+2) = pair 1 2 ∧ after y o (16*k+2) = pair 3 3 ∧
    after z (o+1024) (16*k+0) = pair 0 1 ∧
    after z (o+1024) (16*k+1) = pair 3 0 := by
  dsimp only
  rw [a.after k 1,a.flipY.after k 1,a.after k 2,a.flipY.after k 2,
      a.once.flipX.after k 0,a.once.flipX.after k 1]
  decide +kernel

end Interleave
end Rule30.CoupledCPU
