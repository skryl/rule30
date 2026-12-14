import Rule30.Quad.GliderChoiceGate

/-! During a wait the three parts of a station cycle through 46
phases. The transfer and ordinary lookup have different shifts.
The complete station advances the spatial clock by −4. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet Plan.Packed
open Table (Stable)

inductive Kind where
  | mode (d : Pair)
  | send

def Kind.width : Kind → Nat
  | .mode _ => 2753
  | .send => 3760

def Kind.bits : Kind → Nat
  | .mode d => card d
  | .send => transfer

def Kind.shift : Kind → Nat
  | .mode _ => 0
  | .send => 36

def tile (c : Kind) (r : Nat) :=
  evolve (join 1 c.width c.bits (evolve Table.track 44)) (r%46)

def Block (x : Row) (j : Int) (c : Kind) (r : Nat) := Has x j c.width (tile c r)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4000000 in
private theorem cycle (c : Kind) (i : Fin 46) :
    agree 2 (tile c i.val) (Table.line (c.shift+i.val))=true ∧
    agree c.width (update 1 (join 1 c.width (tile c i.val) (Table.line (44+i.val))))
      (tile c (i.val+1))=true := by
  cases c with
  | mode d =>
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> decide +revert +kernel
  | send => decide +revert +kernel

variable {x y : Row} {j : Int} {c : Kind} {r u p t : Nat}

theorem Block.align (h : Block x j c r) (e : r%46=u%46) : Block x j c u := by
  unfold Block tile at *
  rwa [←e]

theorem Block.keep (h : Block x j c r) (g : Courier.Below y x (j+c.width)) : Block y j c r := by
  intro i hi
  rw [g _ (by omega)]
  exact h i hi

theorem Block.read (h : Block x j c 0) : Has x j c.width c.bits := by
  refine Has.replace h (Nat.le_refl _) ?_
  cases c with
  | mode d =>
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> decide +kernel
  | send => decide +kernel

theorem Block.seam (h : Block x j c r) : Has x j 2 (Table.line (c.shift+r)) := by
  refine Has.replace h (by cases c <;> simp [Kind.width]) ?_
  have e := (cycle c ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,Table.line,Nat.mod_mod,Nat.add_mod_mod] using e

theorem Block.next (h : Block x j c r) (g : Has x (j+c.width) 2 (Table.line (44+r))) :
    Block (frame x 1) j c (r+1) := by
  refine (after (Has.append h g) 1 (m:=c.width) (by omega)).replace (Nat.le_refl _) ?_
  have e := (cycle c ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,Table.line,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using e

theorem Block.wait (h : Block x j c r) (g : Stable x (j+c.width) p t) (eq : p%46=(44+r)%46) :
    Block (frame x t) j c (r+t) := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun i hi => g i (by omega))).next
    rw [Table.line_eq (s:=p+t) (by omega)]
    exact g _ (by omega)

theorem Block.stable (h : Block x j c r) (g : Stable x (j+c.width) p t) (eq : p%46=(44+r)%46) :
    Stable x j (c.shift+r) t := by
  intro i hi
  rw [Nat.add_assoc]
  exact (h.wait (t:=i) (fun k hk => g k (by omega)) eq).seam

theorem realign (h : Stable x j r t) (e : r%46=u%46) : Stable x j u t := by
  intro i hi
  rw [Table.line_eq (s:=r+i) (by omega)]
  exact h i hi

theorem chain (h : Stable x j r t) (g : Stable (frame x t) j p u) (e : p%46=(r+t)%46) :
    Stable x j r (t+u) := h.append (realign g e)

end Rule30.Quad.Glider.Choice
