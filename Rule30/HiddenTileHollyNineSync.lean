import Rule30.HiddenTileHollyNineSignal

/-! Recognize a missing high without a clock input. Every proposed
start time either places its defect in a controlled stretch of stock
or overlaps the common blank before the following launch. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass (bit stock)

def found (x : Row) (t : Nat) := ∀u,u<4096 → run x (t+u) sensor=beat 0 u

variable {x : Row} {f : Feed} {i : Phase} {t k : Nat}

theorem cyclic (p j u : Nat) (e : j%101=u%101) : rhythm p j=rhythm p u := by
  rw [rhythm,rhythm]
  exact bit.same (by omega)

theorem normal (u : Nat) (e : u≠486) : beat 0 u=rhythm 5 u := by
  rw [beat,if_neg (by omega),rhythm,stock]
  exact bit.same (by omega)

theorem changed (o : Op) (i : Phase) (h : active o i) (u : Nat) :
    heard o i u=beat 0 u := by
  by_cases a : u=486
  · rw [heard,if_pos ⟨h,a⟩,beat,if_pos ⟨rfl,a⟩]
  rw [heard,if_neg (by omega),h.1,normal _ a]

theorem drop (o : Op) (i : Phase) (u : Nat)
    (a : heard o i u=false) (b : heard o i (u+101)=true) :
    active o i ∧ u=486 := by
  rw [heard] at a b
  apply Decidable.byContradiction;intro h
  rw [if_neg h,cyclic _ _ (u+101) (by omega)] at a
  rw [a] at b
  split at b <;> contradiction

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

private theorem lit : ∀d : Fin 101,∀u : Fin 10,
    (∀v : Fin 10,v≠u → rhythm 5 (d.val+v.val)=false) → False := by decide +kernel

theorem high (s : Nat) : ∃u : Fin 10,beat 0 (s+u.val)=true := by
  apply Classical.byContradiction
  intro h
  let u : Fin 10 := ⟨(486-s)%10,by omega⟩
  apply lit ⟨s%101,by omega⟩ u
  intro v l
  have a : s+v.val≠486 := by
    intro e
    apply l
    apply Fin.ext
    dsimp [u]
    omega
  have z : beat 0 (s+v.val)=false := Bool.eq_false_iff.mpr fun e => h ⟨v,e⟩
  rw [normal _ a] at z
  exact (cyclic _ _ _ (by dsimp;omega)).trans z

theorem alignedDrop (g : Aligned x f 0 i) (h : found x t)
    (a : anchor k≤t+486) (l : t+587≤anchor k+9500) :
    t=anchor k ∧ active (f k) (state f 0 i k) := by
  let u := t+486-anchor k
  have q := h 486 (by decide)
  have b := h 587 (by decide)
  rw [show beat 0 486=false by decide,show t+486=anchor k+u by unfold u;omega,
    g.hears _ _ (by unfold u;omega)] at q
  rw [show beat 0 587=true by decide,show t+587=anchor k+(u+101) by unfold u;omega,
    g.hears _ _ (by unfold u;omega)] at b
  obtain ⟨p,e⟩ := drop _ _ _ q b
  exact ⟨by unfold u at e;omega,p⟩

theorem excluded (g : Aligned x f 0 i) (h : found x t)
    (a : t+486<anchor k) (l : anchor k≤t+4096) : False := by
  let s := period*k+700-t
  obtain ⟨u,v⟩ := high s
  unfold anchor at a l
  rw [←h _ (by unfold s;omega),
    show t+(s+u.val)=period*k+(700+u.val) by unfold s;omega,g.blank] at v
  contradiction

theorem Aligned.decode (g : Aligned x f 0 i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ active (f k) (state f 0 i k) := by
  constructor
  · intro h
    have a : 952≤t+486 := by
      apply Decidable.byContradiction;intro p
      exact excluded g h (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t+486-952)/period
    have z : anchor k≤t+486 ∧ t+486<anchor (k+1) := by unfold k anchor period;omega
    have u : t+587≤anchor k+9500 := by
      apply Decidable.byContradiction;intro b
      exact excluded g h z.2 (by unfold anchor period at *;omega)
    exact ⟨k,alignedDrop g h z.1 u⟩
  rintro ⟨k,rfl,e⟩ j l
  rw [g.hears _ _ (by omega),changed _ _ e]

end Rule30.HiddenTile.Holly.Home.Nine
