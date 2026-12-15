import Rule30.HiddenTileRestartCheck

/-!
The alternating stripe has a controlled rightward expansion even
against an arbitrary continuation. Every nine ordinary ticks it
adds at least two sites. A finite stripe may lose a site on the
left each tick.
-/
namespace Rule30.HiddenTile.Restart

def Bar (x : Row) (t : Nat) (a b : Int) :=
  ∀ i, a≤i → i≤b → run x t i=decide (i%2=0)

variable {x : Row} {t k p : Nat} {a b : Int}

theorem Bar.move (h : Bar x t a b) (even : b%2=0) (u : Nat) :
    Bar x (t+u) (a+↑u) b := by
  induction u with
  | zero => simpa only [Nat.add_zero,Int.natCast_zero,Int.add_zero] using h
  | succ u ih =>
    intro i lo hi
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega) (by omega),ih i (by omega) hi]
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠0 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega) (by omega),decide_eq_false g,
      decide_eq_true (show (i-1)%2=0 by omega),decide_eq_true (show (i+1)%2=0 by omega)]
    rfl

theorem packed (x : Row) (j : Int) (n : Nat) : ∃ p<2^n, Strip x j n p := by
  induction n with
  | zero => exact ⟨0,by decide,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨p,l,w⟩ := ih
    rw [Nat.pow_succ]
    have q := Nat.mod_lt p (Nat.pow_pos (by decide : 0<2) (n:=n))
    rcases w.branch with a|a
    · exact ⟨_,by omega,a⟩
    exact ⟨_,by omega,a⟩

def push (p : Nat) := tick (2*p+1)
def advance (p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => push (advance p n)

set_option maxHeartbeats 5000000 in
theorem nine : ∀ p : Fin 2048, advance p.val 9%4=2 := by decide +kernel

theorem pushStep (h : Strip (run x t) (b+1) k p) (pin : run x t b=true) :
    Strip (run x (t+1)) (b+1) (k-1) (push p) := by
  have z : Strip (run x t) (b+1-↑(1:Nat)) 1 1 := by
    intro i hi
    rw [show b+1-↑(1:Nat)+↑i=b by omega,show i=0 by omega,pin];rfl
  have w := Pace.join z h (by decide)
  intro i hi
  rw [run,step,push,tick_bit]
  rw [show b+1+↑i-1=b+1-↑(1:Nat)+↑i by omega,w i (by omega)]
  rw [show b+1+↑i=b+1-↑(1:Nat)+↑(i+1) by omega,w (i+1) (by omega)]
  rw [show b+1-↑(1:Nat)+↑(i+1)+1=b+1-↑(1:Nat)+↑(i+2) by omega,w (i+2) (by omega)]

theorem Bar.grow (h : Bar x t a b) (even : b%2=0) (lo : a+9≤b) :
    Bar x (t+9) (a+9) (b+2) := by
  obtain ⟨p,l,w⟩ := packed (run x t) (b+1) 11
  have g (u : Nat) (hu : u≤9) : Strip (run x (t+u)) (b+1) (11-u) (advance p u) := by
    induction u with
    | zero => exact w
    | succ u ih =>
      have pin := h.move even u b (by omega) (by omega)
      rw [decide_eq_true even] at pin
      rw [←Nat.add_assoc,show 11-(u+1)=11-u-1 by omega]
      exact pushStep (ih (by omega)) pin
  have f := (g 9 (by decide)).trim (m:=2) (by decide) (nine ⟨p,l⟩)
  intro i s e
  by_cases z : i≤b
  · exact h.move even 9 i (by omega) z
  by_cases a : i=b+1
  · rw [a,decide_eq_false (by omega)]
    simpa using f 0 (by decide)
  rw [show i=b+2 by omega,decide_eq_true (by omega)]
  have q := f 1 (by decide)
  rw [show b+1+↑(1:Nat)=b+2 by omega] at q
  exact q

end Rule30.HiddenTile.Restart
