import Rule30.QuickLibrarySteerPicketCascadeCompare

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A separate pair of rows isolates site 16 without changing
the rest of the source. This tests the raw upstream pin itself. -/

def twin (b : Bool) (u : Row) : Row := fun i =>
  if i<0 then stock i else if i<26 then
    (if b then (0x1497efd:Nat) else 0x1487efd).testBit i.toNat else u (i-26)

theorem same (u : Row) (j : Int) (l : j≠16) : twin false u j=twin true u j := by
  have p : ∀k : Fin 26,k.val≠16 →
      (0x1487efd:Nat).testBit k.val=(0x1497efd:Nat).testBit k.val := by decide
  unfold twin
  split
  · rfl
  split
  · exact p ⟨j.toNat,by omega⟩ (by dsimp;omega)
  rfl

theorem boot (b : Bool) (u : Row) :
    twin b u 16=b ∧ Page (twin b u) (if b then 9 else 0) := by
  refine ⟨by cases b <;> rfl,?_,by cases b <;> decide,?_⟩
  · intro i l
    by_cases q : i<0
    · rw [twin,if_pos q]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases b <;> rfl
  cases b
  · refine ⟨0x1487efd,List.mem_cons_self,?_⟩
    change Has (twin false u) 0 26 0x1487efd
    intro i l
    rw [twin,if_neg (by omega),if_pos (by omega),show (0+↑i:Int).toNat=i by omega];rfl
  refine ⟨0x1497efd,List.mem_cons_self,?_⟩
  change Has (twin true u) 0 25 0x1497efd
  intro i l
  rw [twin,if_neg (by omega),if_pos (by omega),show (0+↑i:Int).toNat=i by omega];rfl

variable {x : Row}

theorem lowPin (h : Page x 0) :
    (∀k<8,run x (4*k) 9=true) ∧ run x 32 9=false ∧
    trip x 19 ∧ answer x 19 ∧ compare x 8 255 := by
  have p (n : Nat) (l : n≤8) : Page (run x (4*n)) n := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Nat.mul_succ,run_add]
      have g := (ih (by omega)).progress.2.2.1 (by omega)
      rw [successor,if_neg (by omega)] at g
      exact g
  have q : quiet x 8 := fun k l => (p k (by omega)).progress.1
  have w := (p 8 (by decide)).progress
  have a : Marker (run x 32) 11 := by
    have g := w.2.2.2 false (by decide)
    rw [show setPin (run x (4*8)) false=run x (4*8) by funext i;simp [setPin]] at g
    exact g
  have b := a.tripAt (by decide)
  have g : trip x 19 := by
    constructor
    · intro k l
      by_cases f : k<8
      · exact q k f
      rw [show 4*k=32+4*(k-8) by omega,run_add]
      exact b.1 _ (by omega)
    rw [show 4*19=32+4*11 by decide,run_add]
    exact b.2
  refine ⟨fun k l => (p k (by omega)).progress.2.1.trans (decide_eq_true (by omega)),
    w.2.1,g,h.head.first g,?_⟩
  exact crossing h.head q ((w.2.2.2 true (by decide)).result (by decide))

theorem highPin (h : Page x 9) :
    (∀k,run x (4*k) 9=true) ∧ answer x 255 ∧ compare x 8 8 := by
  have p (n : Nat) : Page (run x (4*n)) (if n<4 then 9+n else 13+n%2) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Nat.mul_succ,run_add]
      have g := ih.progress.2.2.1 (by split <;> omega)
      rw [show successor (if n<4 then 9+n else 13+n%2)=
          (if n+1<4 then 9+(n+1) else 13+(n+1)%2) by
        unfold successor;split <;> split <;> split <;> omega] at g
      exact g
  have q (m : Nat) : quiet x m := fun k _ => (p k).progress.1
  refine ⟨fun k => (p k).progress.2.1.trans (decide_eq_true (by split <;> omega)),?_,?_⟩
  · exact fun t => h.head.beforeTrip (q (t+1)) t (by omega)
  exact crossing h.head (q 8) (((p 8).progress.2.2.2 true (by decide)).result (by decide))

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
