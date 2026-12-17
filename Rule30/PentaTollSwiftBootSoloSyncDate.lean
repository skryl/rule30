import Rule30.PentaTollSwiftBootSoloSync

/-! Forty samples of a single western site isolate the exact
start of an open turn. The signal excludes every intermediate
phase, including the eastern receiver's unprotected interval. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

def Signal (x : Row) (t : Nat) :=
  run x (t+11172) (-5590)=false ∧
  (∀j : Fin 8,run x (t+11235+(327+j.val)) (-5590)=beat 1 (327+j.val)) ∧
  (∀j : Fin 31,run x (t+11235+probe j) (-5590)=true)

variable {x : Row} {t k : Nat}

theorem Timed.marked (h : Timed x) (k : Nat) : Signal x (69537*k) := by
  refine ⟨h.blank k 902 (by decide) (by decide),fun j=>h.stock k _ (by omega),?_⟩
  intro j
  have := (highs j).1
  exact (h.stock k (probe j) (by unfold probe;omega)).trans (high j)

theorem Timed.before (h : Timed x) (g : Signal x t)
    (l : t+11235<anchor k) (r : anchor k≤t+11235+17753) : False := by
  let d := anchor k-(t+11235)
  have f : t+11235+d=anchor k := by unfold d;omega
  by_cases s : d<101
  · have e := unique ⟨101-d,by omega⟩ (by
      intro j
      rw [←g.2.1 j,show t+11235+(327+j.val)=anchor k+(327+j.val-d) by omega,
        h.stock _ _ (by omega)]
      exact harmonic _ _ (by dsimp only;omega))
    dsimp only at e
    omega
  let j : Fin 31 := ⟨(d-101)/570,by omega⟩
  have e : j.val=(d-101)/570 := rfl
  have := (highs j).1
  let z := 965+probe j-d
  have a : 325≤z ∧ z≤905 := by unfold z probe;omega
  have m := h.blank k z a.1 a.2
  rw [show depart k+z=t+11235+probe j by unfold z;unfold depart anchor at *;omega,g.2.2] at m
  exact Bool.false_ne_true m.symm

theorem Timed.later (h : Timed x) (g : Signal x t)
    (l : anchor k≤t+11235) (r : t+11235≤anchor k+51783) : t+11235=anchor k := by
  let d := t+11235-anchor k
  have f : anchor k+d=t+11235 := by unfold d;omega
  have e := unique ⟨d%101,by omega⟩ (by
    intro j
    rw [←g.2.1 j,←f,Nat.add_assoc,h.stock _ _ (by omega)]
    exact harmonic _ _ (by dsimp only;omega))
  dsimp only at e
  by_cases a : d=0
  · omega
  have v := h.stock k (d-63) (by omega)
  rw [show anchor k+(d-63)=t+11172 by omega,g.1,harmonic (d-63) 38 (by omega),
    show beat 1 38=true by decide +kernel] at v
  exact False.elim (Bool.false_ne_true v)

theorem Timed.aligned (h : Timed x) (t : Nat) :
    Signal x t ↔ ∃k,t=69537*k := by
  constructor
  · intro g
    let k := t/69537
    have z : anchor k≤t+11235 ∧ t+11235<anchor (k+1) := by unfold k anchor period;omega
    have b : t+11235≤anchor k+51783 := by
      apply Decidable.byContradiction
      intro e
      exact h.before g z.2 (by unfold anchor period at *;omega)
    have := h.later g z.1 b
    exact ⟨k,by unfold anchor period at *;omega⟩
  rintro ⟨k,rfl⟩
  exact h.marked k

def clock (x : Row) := Signal (run x 344) 0

theorem slide (x : Row) (t : Nat) : clock (run x t) ↔ Signal (run x 344) t := by
  rw [clock,←run_add,Nat.add_comm t,run_add]
  simp only [Signal,←run_add,Nat.add_assoc,Nat.zero_add]

theorem dates (p : Phase) (q : Bool) (u : Attach.East) (t : Nat) :
    clock (run (Attach.board p.tape q u) t) ↔ ∃k,t=69537*k := by
  rw [slide]
  exact (timed p q u).aligned t

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
