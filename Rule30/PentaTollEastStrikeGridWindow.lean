import Rule30.PentaTollEastStrikeGridInstall

/-! A single fixed site certifies a pair of spatial words on every tick.
The second launch may depend on the stored state. It only has to fire
whenever the first does. -/
namespace Rule30.Penta.Toll.East.StrikeGrid
open ForwardLoom.B75
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

open ForwardLoom.B75.Strike (trace confirms stop)

/-- One fixed sensor. Each window reads 4096 consecutive bits at −881. -/
def single (x : Row) (t : Nat) := trace x t ∧ trace x (t+113211)

theorem confirmsPair {x : Row} {t : Nat} (h : pair x t) : single x t :=
  ⟨confirms h.1,confirms h.2⟩

structure Window (x : Row) (a : Bool) : Prop where
  signal : Strike.Region (run x 19) 113192 (a=true)
  guard : ∃b : Bool, (a=true → b=true) ∧ Strike.Region (run x 113230) 326232 (b=true)

theorem Zone.window {x : Row} {a : Bool} (z : Zone x a) : Window x a :=
  ⟨z.signal,true,fun _ => rfl,z.guard⟩

namespace Window
variable {x : Row} {t : Nat} {a : Bool} {events : Nat → Bool}

theorem shiftTrace (x : Row) (s t : Nat) : trace x (s+t) ↔ trace (run x s) t := by
  simp only [trace,Nat.add_assoc,run_add]

theorem primaryTrace (z : Window (run x 69537) a) (l : 69537≤t) (u : t<182767)
    (h : trace x t) : t=70515 ∧ a=true := by
  have w := z.signal
  obtain ⟨_,_,g⟩ := z.guard
  have b := g.blank
  rw [←run_add] at w b
  by_cases e : t<69556
  · exact False.elim (stop w.blank h (by omega) (by omega))
  have v : trace (run x 69556) (t-69556) := by
    rw [←shiftTrace,show 69556+(t-69556)=t by omega]
    exact h
  by_cases f : t-69556<113192
  · rcases w.only _ f v with ⟨d,g⟩|d
    · exact ⟨by omega,g⟩
    exact False.elim (stop b h (by omega) (by omega))
  exact False.elim (stop b h (by omega) (by omega))

theorem markerTrace (z : Window (run x 69537) a) (l : 182767≤t) (u : t<505633)
    (h : trace x t) : t=183726 := by
  obtain ⟨_,_,w⟩ := z.guard
  rw [←run_add] at w
  have v : trace (run x 182767) (t-182767) := by
    rw [←shiftTrace,show 182767+(t-182767)=t by omega]
    exact h
  rcases w.only _ (by omega) v with ⟨d,_⟩|d <;> omega

/-- The evidence for two adjacent slots need not use the same commands. -/
theorem window {b : Bool} (z : Window (run x 69537) a)
    (q : Window (run (run x 524288) 69537) b) (u : t<524288) :
    (single x t → t=70515 ∧ a=true) ∧ (t=70515 ∧ a=true → pair x t) := by
  constructor
  · rintro ⟨w,d⟩
    by_cases e : t<69537
    · have := (primaryTrace z (by omega) (by omega) d).1
      omega
    by_cases v : t<182767
    · exact primaryTrace z (by omega) v w
    by_cases s : t<505633
    · have h := markerTrace z (by omega) s w
      have := markerTrace z (by omega) (by omega) d
      omega
    have g : trace (run x 524288) (t+113211-524288) := by
      rw [←shiftTrace,show 524288+(t+113211-524288)=t+113211 by omega]
      exact d
    have := (primaryTrace q (by omega) (by omega) g).1
    omega
  rintro ⟨rfl,h⟩
  obtain ⟨_,g,b⟩ := z.guard
  have r := z.signal.shows h
  have s := b.shows (g h)
  rw [←run_add,←run_add] at r s
  exact ⟨r,s⟩

def Tracks (x : Row) (events : Nat → Bool) :=
  ∀k, Window (run x (524288*k+69537)) (events k)

theorem atOffset (h : Tracks x events) (k : Nat) (u : t<524288) :
    (single x (524288*k+t) → t=70515 ∧ events k=true) ∧
    (t=70515 ∧ events k=true → pair x (524288*k+t)) := by
  have a := h k
  have b := h (k+1)
  rw [run_add] at a
  rw [Nat.mul_succ,run_add,run_add] at b
  rw [single,Nat.add_assoc,shiftTrace x _ t,shiftTrace x _ (t+113211),
    pair,mark,mark,Nat.add_assoc,run_add x _ t,run_add x _ (t+113211)]
  exact window a b u

theorem locate (h : Tracks x events) (z : single x t) :
    ∃k,t=524288*k+70515 ∧ events k=true := by
  let k := t/524288
  have u := (atOffset (t:=t%524288) h k (by omega)).1
  rw [show 524288*k+t%524288=t by unfold k;omega] at u
  obtain ⟨a,b⟩ := u z
  exact ⟨k,by unfold k;omega,b⟩

theorem allTicks (h : Tracks x events) (t : Nat) :
    pair x t ↔ ∃k,t=524288*k+70515 ∧ events k=true := by
  constructor
  · exact fun z => locate h (confirmsPair z)
  rintro ⟨k,rfl,b⟩
  exact (atOffset h k (by decide : 70515<524288)).2 ⟨rfl,b⟩

theorem equivalent (h : Tracks x events) (t : Nat) : single x t ↔ pair x t :=
  ⟨fun z => (allTicks h t).mpr (locate h z),confirmsPair⟩

end Window

/-- The original Grid also needs only this one stationary site. -/
theorem original (u : List Bool) (t : Nat) :
    single (install.row u) t ↔
      ∃k,t=524288*k+70515 ∧ run (install.row u) (524288*k+69108) 168=true := by
  rw [built]
  have h : Window.Tracks (row u) (fun k => run (row u) (524288*k+69108) 168) :=
    fun k => (every (seed u) k).window
  exact (Window.equivalent h t).trans (allTicks (seed u) t)

end Rule30.Penta.Toll.East.StrikeGrid
