import Rule30.Quad.GliderTallyLayout

/-!
All records support the same 23-tick boundary signal throughout
the 46 phases of the interior. The two copies of the active control
are literal cells. Their values at a visit depend on its time.
-/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet Plan.Packed
open Table (Stable)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4000000 in
private theorem tileCheck (c : Card) (r : Fin 46) :
    agree 2 (tile c r.val) (clock r.val)=true ∧
    agree 2524 (update 1 (join 1 2524 (tile c r.val) (clock r.val)))
      (tile c (r.val+1))=true := by
  cases c with
  | probe a b => cases a <;> cases b <;> decide +revert +kernel
  | _ => decide +revert +kernel

theorem clock_eq {r s : Nat} (e : r%23=s%23) : clock r=clock s := by
  have periodic (i : Fin 46) : clock i.val=clock (i.val%23) := by decide +revert +kernel
  have f (n : Nat) : clock n=clock (n%23) := by
    have a := periodic ⟨n%46,Nat.mod_lt _ (by decide)⟩
    dsimp only at a
    rw [show n%46%23=n%23 by omega] at a
    exact (Table.line_eq (r:=44+n) (s:=44+n%46) (by omega)).trans a
  rw [f r,f s,e]

abbrev Stream := Nat → Card
def rest (s : Stream) (n : Nat) : Stream := fun i => s (n+i)
def slot (j : Int) (i : Nat) := j-2524*(↑i+1)
def Bank (x : Row) (j : Int) (r : Nat) (s : Stream) :=
  ∀ i,Has x (slot j i) 2524 (tile (s i) r)

variable {x y : Row} {j : Int} {s : Stream} {c : Card} {q : Bool}
variable {r t u : Nat} {a b : Bool}

theorem tile_eq (e : r%46=u%46) : tile c r=tile c u := by unfold tile;rw [e]

theorem Stored.active (h : Stored x j c q) :
    x (j+2435)=q ∧ x (j+2467)=q := by
  have f : (waiting c q).testBit 2435=q ∧ (waiting c q).testBit 2467=q := by
    cases c with
    | probe a b => cases a <;> cases b <;> cases q <;> decide +kernel
    | _ => cases q <;> decide +kernel
  exact ⟨(h 2435 (by decide)).symm.trans f.1,(h 2467 (by decide)).symm.trans f.2⟩

theorem Stored.pair (h : Stored x j (.probe a b) q) :
    x (j+1145)=a ∧ x (j+1144)=(b ^^ q) := by
  have f : (waiting (.probe a b) q).testBit 1145=a ∧
      (waiting (.probe a b) q).testBit 1144=(b ^^ q) := by
    cases a <;> cases b <;> cases q <;> decide +kernel
  exact ⟨(h 1145 (by decide)).symm.trans f.1,(h 1144 (by decide)).symm.trans f.2⟩

theorem Mark.bits (h : Mark x j q) :
    x j=false ∧ x (j+1)=false ∧ x (j+2)=q :=
  ⟨by simpa only [Int.natCast_zero,Int.add_zero] using
        (h 0 (by cases q <;> decide)).symm.trans (show (head q).testBit 0=false by cases q <;> decide),
    (h 1 (by cases q <;> decide)).symm.trans (by cases q <;> decide),
    (h 2 (by cases q <;> decide)).symm.trans (by cases q <;> decide)⟩

theorem seam (h : Has x j 2524 (tile c r)) : Has x j 2 (clock r) := by
  apply h.replace (by decide)
  have e := (tileCheck c ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,clock,Table.line,Nat.mod_mod,Nat.add_mod_mod] using e

theorem advance (h : Has x j 2524 (tile c r)) (g : Has x (j+2524) 2 (clock r)) :
    Has (frame x 1) j 2524 (tile c (r+1)) := by
  apply (after (h.append g) 1 (m:=2524) (by decide)).replace (Nat.le_refl _)
  have e := (tileCheck c ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,clock,Table.line,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using e

theorem Bank.move (h : Bank x j r s) (g : Has x j 2 (clock r)) :
    Bank (frame x 1) j (r+1) s := by
  intro i
  apply advance (h i)
  cases i with
  | zero =>
    rw [show slot j 0+2524=j by unfold slot;omega]
    exact g
  | succ i =>
    rw [show slot j (i+1)+2524=slot j i by unfold slot;omega]
    exact seam (h i)

theorem Bank.align (h : Bank x j r s) (e : r%46=u%46) : Bank x j u s := by
  intro i
  rw [tile_eq (r:=u) e.symm]
  exact h i

theorem Bank.keep (h : Bank x j r s) (g : Courier.Below y x j) : Bank y j r s := by
  intro k i hi
  rw [g _ (by unfold slot;omega)]
  exact h k i hi

theorem Bank.wait (h : Bank x j r s) (e : r%23=0) (g : Stable x j 44 t) :
    Bank (frame x t) j (r+t) s := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun i hi => g i (by omega))).move
    rw [clock_eq (s:=t) (by omega)]
    exact g _ (by omega)

theorem Bank.first (h : Bank x j (phase q) s) : Stored x (j-2524) (s 0) q := by
  rw [show j-2524=slot j 0 by unfold slot;omega]
  exact h 0

theorem Bank.drop (h : Bank x j r s) (n : Nat) :
    Bank x (j-2524*↑n) r (rest s n) := by
  intro i
  rw [rest,show slot (j-2524*↑n) i=slot j (n+i) by unfold slot;omega]
  exact h _

theorem Bank.tail (h : Bank x j r s) : Bank x (j-2524) r (rest s 1) := by
  simpa only [Int.natCast_one,Int.mul_one] using h.drop 1

theorem phase_zero (q : Bool) : phase q%23=0 := by cases q <;> decide

theorem Bank.quiet (h : Bank x j (phase q) s) (g : Stable x j 44 t) :
    Stable x (j-2524) 44 t := by
  intro i hi
  have f := h.wait (phase_zero q) (t:=i) (fun k hk => g k (by omega))
  have a := seam (f 0)
  rw [show slot j 0=j-2524 by unfold slot;omega,clock_eq (s:=i) (by have := phase_zero q;omega)] at a
  exact a

end Rule30.Quad.Glider.Tally
