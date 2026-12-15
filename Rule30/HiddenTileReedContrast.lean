import Rule30.HiddenTileReedQueue

/-! Remove just the rearming pulse from the western installation.
The same ordinary input then leaves the first bit stored forever,
even though the raw generated head is farther east. -/
namespace Rule30.HiddenTile.Reed
open Mast (detector)

def plain (a b : Bool) := Mast.row (seed a b)

def drive (t z : Nat) : Nat → Nat
  | 0 => z+1
  | n+1 =>
    let k := drive t z n
    let p := (t+n)%14
    let c := Mast.clock p
    if k != 0 && ((c || (k-1).testBit 0)==(c || Mast.shield p))
    then Acorn.packed c (k-1)+1 else 0

theorem driven {x : Row} {t z n : Nat} (h : Mast.Exact x t z)
    (g : drive t z n≠0) :
    Mast.Exact (run x n) (t+n) (drive t z n-1) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [drive] at g ⊢
    split at g
    · rename_i f
      rw [if_pos f,Nat.add_sub_cancel]
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at f
      have v := ih f.1
      have e := f.2
      rw [←v.2 1 0 (by decide)] at e
      refine ⟨?_,?_⟩
      · rw [show (t+(n+1))%14=((t+n)%14+1)%14 by omega]
        exact v.1.next (by omega) e
      intro w
      rw [←v.1.pin]
      exact (v.2 (w+1)).next
    contradiction

def hold (a b : Bool) : Bool :=
  let k := drive 0 (seed a b) 350
  let v := drive 350 (k-1) 350
  k != 0 && v != 0 && Mast.member a 0 ((v-1)%2^Mast.width a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem holds : ∀ a b : Bool,hold a b=true := by decide +kernel

variable (a b : Bool)

theorem frozen : Mast.State a (run (plain a b) 700) 0 := by
  have f := holds a b
  simp only [hold,Bool.and_eq_true,bne_iff_ne] at f
  have h := driven (Mast.installed _) f.1.1
  have g := driven h f.1.2
  rw [←run_add] at g
  refine ⟨g.1,?_⟩
  rw [plain,show 700=350+350 by decide,(g.2 _).value]
  exact f.2

theorem replaced : Mast.State b (run (start a b) 4701) 0 := by
  have u : delay a b≤476 ∧ delay a b%14=0 := by cases a <;> cases b <;> decide
  have h := (stored a b).2.2.after (476-delay a b)
  rw [←run_add,←run_add,show 4225-0+(delay a b+(476-delay a b))=4701 by omega,
    show (476-delay a b)%14=0 by omega] at h
  exact h

theorem contrast (k : Nat) :
    run (plain a b) (700+14*k) 0=a ∧
    run (start a b) (4701+14*k) 0=b := by
  rw [run_add,run_add]
  exact ⟨(frozen a b).readback k,(replaced a b).readback k⟩

theorem earlyOnly (t : Nat) (l : t≤4111) :
    detector.fires (run (start a b) t) ↔ early a t=true := by
  rw [reports,Train,early_iff]
  exact or_iff_left (by rintro ⟨_,k,e⟩;omega)

theorem lateOnly (t : Nat) (l : 4701≤t) :
    detector.fires (run (start a b) t) ↔ b=true ∧ t%14=6 := by
  have h := (replaced a b).reports (t-4701)
  rw [←run_add,show 4701+(t-4701)=t by omega] at h
  rw [h]
  exact and_congr_right fun _ => by omega

end Rule30.HiddenTile.Reed
