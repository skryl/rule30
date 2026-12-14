import Rule30.Quad.GliderTableGate

/-! Two waiting records with identical boundary columns. A transit
can meet any sequence of these, including a periodic alternating
sequence in which the last result addresses the next lookup. -/
namespace Rule30.Quad.Glider.Table
open Packet Plan.Packed Ruler

def base (d : Bool) := if d then record else track

def tile (d : Bool) (r : Nat) :=
  evolve (join 1 2753 (base d) (evolve track 44)) (r%46)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3000000 in
private theorem tileCheck (d : Bool) (r : Fin 46) :
    agree 2 (tile d r.val) (line r.val)=true ∧
    agree 2753 (update 1 (join 1 2753 (tile d r.val) (line (44+r.val))))
      (tile d (r.val+1))=true := by
  decide +revert +kernel

variable {j : Int} {x : Row} {r t s : Nat} {d : Bool}

theorem tile_eq (d : Bool) (h : r%46=s%46) : tile d r=tile d s := by unfold tile;rw [h]

theorem line_eq (h : r%46=s%46) : line r=line s := by unfold line;rw [h]

theorem tileBase (h : Has x j 2753 (tile d 0)) : Has x j 2753 (base d) :=
  h.replace (Nat.le_refl _) (by cases d <;> decide +kernel)

theorem seam (h : Has x j 2753 (tile d r)) : Has x j 2 (line r) := by
  apply h.replace (by decide)
  have e := (tileCheck d ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,line,Nat.mod_mod] using e

theorem tick (h : Has x j 2753 (tile d r)) (e : Has x (j+2753) 2 (line (44+r))) :
    Has (frame x 1) j 2753 (tile d (r+1)) := by
  apply (after (h.append e) 1 (m:=2753) (by decide)).replace (Nat.le_refl _)
  have a := (tileCheck d ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,line,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using a

def slot (j : Int) (i : Nat) := j-2753*(↑i+1)

def Tape (x : Row) (j : Int) (r : Nat) (u : Nat → Bool) :=
  ∀ i, Has x (slot j i) 2753 (tile (u i) (r+2*i))

def skip (u : Nat → Bool) (s : Nat) (i : Nat) := u (s+i)

variable {u : Nat → Bool} {q : Bool}

theorem Tape.align (h : Tape x j r u) (e : r%46=s%46) : Tape x j s u := by
  intro i
  rw [tile_eq _ (s:=r+2*i) (by rw [Nat.add_mod s,Nat.add_mod r,e])]
  exact h i

theorem Tape.head (h : Tape x j 0 u) : Has x (j-2753) 2753 (base (u 0)) := by
  have e := h 0
  rw [show slot j 0=j-2753 by unfold slot;omega] at e
  exact tileBase e

theorem Tape.rest (h : Tape x j r u) : Tape x (j-2753) (r+2) (skip u 1) := by
  intro i
  rw [show slot (j-2753) i=slot j (1+i) by unfold slot;omega,
    show r+2+2*i=r+2*(1+i) by omega]
  exact h _

theorem Tape.move (h : Tape x j r u) (k : Has x j 2 (line (44+r))) :
    Tape (frame x 1) j (r+1) u := by
  intro i
  rw [show r+1+2*i=r+2*i+1 by omega]
  apply tick (h i)
  cases i with
  | zero =>
    rw [show slot j 0+2753=j by unfold slot;omega,show r+2*0=r by omega]
    exact k
  | succ i =>
    rw [show slot j (i+1)+2753=slot j i by unfold slot;omega,
      line_eq (s:=r+2*i) (by omega)]
    exact seam (h i)

theorem Tape.wait (h : Tape x j 2 u) (k : Stable x j 0 t) : Tape (frame x t) j (2+t) u := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun s hs => k s (by omega))).move
    rw [line_eq (s:=0+t) (by omega)]
    exact k _ (by omega)

theorem Tape.advance (h : Tape x j 0 u) (p : Port x j q) :
    let y := frame x 2114
    let k := j-2753
    Tape y k 0 (skip u 1) ∧ Port y k (q ^^ u 0) := by
  have e := h.head
  have w : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact p
  have a : Stable x (j-2753) 0 2114 ∧ Port (frame x 2114) (j-2753) (q ^^ u 0) := by
    cases d : u 0
    · rw [d] at e
      rw [Bool.xor_false]
      exact carryOn e w.signal
    rw [d] at e
    have s : Stored x (j-2753) true false :=
      e.replace (Nat.le_refl _) (by decide +kernel)
    rw [show (q ^^ true)=pick true false q by cases q <;> decide]
    exact cross s w
  exact ⟨(h.rest.wait a.1).align (by decide),a.2⟩

end Rule30.Quad.Glider.Table
