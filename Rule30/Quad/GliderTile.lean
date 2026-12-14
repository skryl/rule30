import Rule30.Quad.GliderCone

/-! Two 523-cell, period-46 records sharing both boundary signals.
At the chosen phase a literal site contains the datum. Another
literal site exchanges the two values every 23 ticks. -/
namespace Rule30.Quad.Glider
open Packet Plan.Packed Ruler

def word : Bool → Nat
  | false => 0x7b2d93056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e5553aafd532f3349cc77989b4be9b69f9573927242a0569608c5ea19a31cd7e910a32f
  | true  => 0x7b2d93056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e555d3c95c972bdbba1cea9c21ace06af7a6f4c145c20ecdbf54754386ae9a0543fa32f

def tile (b : Bool) (p : Nat) :=
  evolve (join 1 523 (word b) (Hidden.code false)) (p%46)

def Entry (x : Row) (j : Int) : Bool → Prop
  | false => Clock x j 0
  | true => Has x j 4 4

theorem marks (b : Bool) :
    agree 523 (tile b 0) (word b)=true ∧ (tile b 0).testBit 267=b ∧
    (tile b 0).testBit 40=b ∧ (tile b 23).testBit 40=(!b) := by
  decide +revert +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem closed (b : Bool) (p : Fin 46) :
    agree 2 (tile b p.val) (rail (p.val+24))=true ∧
    agree 523 (update 1 (join 1 523 (tile b p.val) (rail p.val))) (tile b (p.val+1))=true ∧
    (tile false p.val).testBit 267≠(tile true p.val).testBit 267 := by
  decide +revert +kernel

theorem tile_eq {p q : Nat} (b : Bool) (e : p%46=q%46) : tile b p=tile b q := by
  unfold tile;rw [e]

theorem rail_eq {p q : Nat} (e : p%46=q%46) : rail p=rail q := by
  unfold rail;rw [e]

theorem literal (p : Nat) : (tile false p).testBit 267≠(tile true p).testBit 267 := by
  have h := (closed false ⟨p%46,Nat.mod_lt _ (by decide)⟩).2.2
  simpa only [tile,Nat.mod_mod] using h

variable {p : Nat} {j : Int} {x : Row} {b : Bool}

theorem seam (h : Has x j 523 (tile b p)) : Has x j 2 (rail (p+24)) := by
  apply h.replace (by decide)
  have a := (closed b ⟨p%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,rail,Nat.mod_mod,Nat.mod_add_mod] using a

theorem advance (h : Has x j 523 (tile b p)) (r : Has x (j+523) 2 (rail p)) :
    Has (frame x 1) j 523 (tile b (p+1)) := by
  apply (after (h.append r) 1 (m:=523) (by decide)).replace (Nat.le_refl _)
  have a := (closed b ⟨p%46,Nat.mod_lt _ (by decide)⟩).2.1
  simpa only [evolve,tile,rail,Nat.mod_mod,Nat.mod_add_mod] using a

theorem continuation (h : Has x j 523 (tile b 0)) (r : Clock x (j+523) 0) (t : Nat) :
    Has (frame x t) j 523 (tile b t) := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add]
    have a := r t
    rw [Nat.zero_add] at a
    exact advance ih a

theorem Clock.delay {t : Nat} (h : Clock x j p) :
    Clock (frame x t) j (p+t) := by
  intro s
  rw [←add,Nat.add_assoc]
  exact h _

theorem Clock.aligned {q : Nat} (h : Clock x j p) (eq : p%46=q%46) :
    Clock x j q := by
  intro s
  have a : (p+s)%46=(q+s)%46 := by
    rw [Nat.add_mod p s,Nat.add_mod q s,eq]
  rw [←rail_eq a]
  exact h s

theorem idle (h : Has x j 523 (tile b 0)) (r : Clock x (j+523) 0) :
    Clock x j 24 := by
  intro s
  rw [Nat.add_comm]
  exact seam (continuation h r s)

end Rule30.Quad.Glider
