import Rule30.Quad.GliderDelay

/-!
Independent records can be stacked at one phase. Crossing any stack
takes 46 ticks per one, on top of 41 periods per input record. No
assumption is made on either exterior beyond the five marker bits.
-/
namespace Rule30.Quad.Glider.Delay
open Packet Plan.Packed Ruler

def tile (b : Bool) (r : Nat) :=
  evolve (join 1 2524 (word b) (evolve (Hidden.code false) 13)) (r%46)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem tileCheck (b : Bool) (r : Fin 46) :
    agree 2 (tile b r.val) (rail (13+r.val))=true ∧
    agree 2524 (update 1 (join 1 2524 (tile b r.val) (rail (13+r.val))))
      (tile b (r.val+1))=true := by
  decide +revert +kernel

theorem literal (b : Bool) : (word b).testBit 758=b := by decide +revert +kernel

variable {j : Int} {x : Row} {b : Bool} {r t : Nat} {w : List Bool}

theorem seam (h : Has x j 2524 (tile b r)) : Has x j 2 (rail (13+r)) := by
  apply h.replace (by decide)
  have a := (tileCheck b ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod] using a

theorem move (h : Has x j 2524 (tile b r)) (e : Has x (j+2524) 2 (rail (13+r))) :
    Has (frame x 1) j 2524 (tile b (r+1)) := by
  apply (after (h.append e) 1 (m:=2524) (by decide)).replace (Nat.le_refl _)
  have a := (tileCheck b ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using a

theorem follow (h : Has x j 2524 (word b)) (e : Quiet x (j+2524) 13 t) :
    Has (frame x t) j 2524 (tile b t) := by
  induction t with
  | zero =>
    rw [origin]
    exact h.replace (Nat.le_refl _) (by cases b <;> decide +kernel)
  | succ t ih =>
    rw [add]
    exact move (ih (fun s hs => e s (by omega))) (e _ (by omega))

/-- A whole record is restored before it is read. -/
theorem ready (h : Has x j 2524 (word b)) (e : Quiet x (j+2524) 13 (46*t)) :
    Quiet x j 13 (46*t) ∧ Has (frame x (46*t)) j 2524 (word b) := by
  constructor
  · intro s hs
    exact seam (follow h (fun i hi => e i (by omega)))
  have u := follow h e
  rw [show tile b (46*t)=tile b 0 by unfold tile;rw [Nat.mul_mod_right]] at u
  exact u.replace (Nat.le_refl _) (by cases b <;> decide +kernel)

def count : List Bool → Nat
  | [] => 0
  | b::w => b.toNat+count w

def units (w : List Bool) := 41*w.length+count w
def elapsed (w : List Bool) := 46*units w

theorem bounded (w : List Bool) : count w≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih => cases b <;> simp [count] <;> omega

/-- The list runs in increasing site order, so its last entry is
encountered first. -/
def Stack (x : Row) (j : Int) : List Bool → Prop
  | [] => Has x j 5 23
  | b::w => Has x j 2524 (word b) ∧ Stack x (j+2524) w

theorem Stack.wave (h : Stack x j w) :
    Quiet x j 13 (elapsed w) ∧ Has (frame x (elapsed w)) j 5 23 := by
  induction w generalizing j with
  | nil =>
    rw [show elapsed []=0 by rfl,origin]
    exact ⟨fun _ ht => by omega,h⟩
  | cons b w ih =>
    rw [Stack] at h
    obtain ⟨tail,signal⟩ := ih h.2
    obtain ⟨pre,restored⟩ := ready h.1 tail
    obtain ⟨passed,mark⟩ := pass restored signal
    have q : Quiet (frame x (elapsed w)) j (13+elapsed w) (span b) := by
      intro s hs
      rw [show rail (13+elapsed w+s)=rail (13+s) by unfold rail elapsed;congr 2;omega]
      exact passed _ hs
    rw [show elapsed (b::w)=elapsed w+span b by
      simp only [elapsed,units,count,span,List.length_cons];omega,add]
    exact ⟨pre.append q,mark⟩

end Rule30.Quad.Glider.Delay
