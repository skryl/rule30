import Rule30.DoubleRelayBobbinTrackRetryColumnPair

/-! Total finite observations. The search limit is a budget for a
trial, never the arrival time used in decoding. On valid input the
first high always occurs within budget at every consulted site. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

def trigger (x : Row) (c : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if x c then 0 else trigger (Rule30.step x) c n+1

theorem triggered {x : Row} {c : Int} {t n : Nat} (h : First x c t) (l : t≤n) :
    trigger x c n=t := by
  induction n generalizing t x with
  | zero => rw [trigger];omega
  | succ n ih =>
    cases t with
    | zero =>
      have v : x c=true := h.1
      rw [trigger,v];rfl
    | succ t =>
      have v : x c=false := h.2 0 (by omega)
      have p : First (Rule30.step x) c t := by
        change First (run x 1) c t
        simp only [First,←run_add]
        exact ⟨by rw [Nat.add_comm];exact h.1,fun i g => h.2 _ (by omega)⟩
      rw [trigger,v,ih p (by omega)]
      rfl

def sense (x : Row) (c : Int) (n : Nat) :=
  let t := trigger x c n
  check (run x (t+1) c) (run x (t+2) c)

theorem senses {x : Row} {c : Int} {b : Badge} {t n : Nat}
    (g : Signal x c b) (h : First x c t) (l : t≤n) : sense x c n=b := by
  obtain ⟨u,f,y⟩ := g
  rw [sense,triggered h l,←f.unique h]
  exact y

def recognize (x : Row) (c e : Int) (n : Nat) : Option Bool :=
  let f := sense x c n
  if f=.pass then if sense x e n=.pass then none else some false
  else if c=e ∧ f=.long then some false else some true

theorem recognized {x : Row} {c e : Int} {b : Option Bool} {t n : Nat}
    (h : Observe x c e b) (p : First x c t) (l : t≤n)
    (q : b≠some true → ∃u,u≤n ∧ First x e u) : recognize x c e n=b := by
  obtain ⟨f,s,z⟩ := h
  rw [recognize,senses s p l]
  split at z
  next v =>
    obtain ⟨g,y,rfl⟩ := z
    obtain ⟨u,a,d⟩ := q (by split <;> simp)
    rw [if_pos v,senses y d a]
  next v => rw [if_neg v,z]

variable (q : Panel) {j t : Nat} {x : Row} {w : Word}

theorem first_view (x : Row) (T a : Nat) (c : Int) (u : Nat) :
    First (run (view x T) a) c u ↔ First (run x a) (c+↑T) u := by
  simp only [First,←run_add,view_run]

theorem first_at (h : Ruler.frame x t=q.deck j w)
    (r k d a : Nat) (l : a≤d) (v : d≤reach q (j+1)) :
    let T := origin q j r k t
    First (run x (T+a)) (q.source-↑d+↑T) (d-a) := by
  intro T
  rw [run_add,←first_view]
  have g : view (run x T) T=send q j r k (q.deck j w) := fired h r k
  rw [g]
  exact armed q (incoming q j r k w) l v

theorem other_at (h : Ruler.frame x t=q.deck j w) (r k a : Nat)
    (l : a≤reach q (j+1)) (v : w.head?≠some true) :
    let T := origin q j r k t
    First (run x (T+a)) (port q (j+2)+↑T) (reach q (j+2)-a) := by
  intro T
  rw [run_add,←first_view]
  have g : view (run x T) T=send q j r k (q.deck j w) := fired h r k
  rw [g]
  have m : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  apply armed q _ (by unfold reach at *;omega) (Nat.le_refl _)
  cases w with
  | nil =>
    apply (q.band ..).mpr
    exact fun i u _ => vacant q j r k i (Int.le_of_lt u)
  | cons b w =>
    cases b
    · exact (low ..).1
    exact False.elim (v rfl)

theorem pair_at (h : Ruler.frame x t=q.deck j w) (r k a : Nat)
    (l : a≤reach q (j+1)) :
    let T := origin q j (r+1) k t
    Observe (run x (T+a)) (port q (j+1)+↑T) (port q (j+2)+↑T) w.head? := by
  intro T
  rw [run_add,←observe_view]
  have g : view (run x T) T=send q j (r+1) k (q.deck j w) := fired h _ _
  rw [g]
  exact observe q j r k a w l

theorem pair_edited (h : Ruler.frame x t=q.deck j []) (r k e a : Nat)
    (l : a≤reach q (j+1)) (z : e≤k) :
    let T := origin q j r k t
    Observe (run (changed q x j t e T) a) (port q (j+1)+↑T) (port q (j+2)+↑T) (some false) := by
  intro T
  rw [←observe_view]
  exact low_block q (obstacle h e r k z) l

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
