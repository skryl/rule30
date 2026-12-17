import Rule30.BobbinLogicRadixUniversal

/-! Two sweeps reading digits followed by a sweep with no new
digit. Earlier low digits are held fixed, the unread count ranges
freely. Each reading is a genuine change in write position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Branch (Quiet rank)
open Energy (threes)
set_option Elab.async false

theorem silent (x : Register) :
    Quiet x.block ↔ (turn (input x 1)).write=(turn (input x 0)).write := by
  constructor
  · intro h
    rw [quietTurn _ h,quietTurn _ h];rfl
  intro e
  apply Classical.byContradiction
  intro g
  have a : Fires x 0 := ⟨fun i l => False.elim (by omega),g⟩
  have u := (a.distinct 1 0).mp e
  contradiction

theorem nextRank (t : Nat) : 5^rank (t+1)∣5^rank t ↔ t%3=2 := by
  constructor
  · intro h
    have a := Nat.le_of_dvd (Nat.pow_pos (by decide)) h
    have b := (Nat.pow_le_pow_iff_right (show 1<5 by decide)).mp a
    unfold rank at b
    omega
  intro h
  rw [show rank (t+1)=rank t by unfold rank;omega];exact Nat.dvd_refl _

def Window (x : Register) (t d : Nat) (y : Register) :=
  ∀n,turns (input x (d+5^rank t*n)) t=input y n

variable {x y : Register} {t d : Nat}

theorem Window.quiet (p : Window x t d y) (h : Full (t+1) x.block) :
    Quiet y.block ↔ t%3=2 := by
  have e := h.firstHit (x:=x) d (5^rank t) (Nat.dvd_refl _)
  have a := p 1
  have b := p 0
  rw [Nat.mul_one] at a
  rw [Nat.mul_zero,Nat.add_zero] at b
  rw [turns,turns,a,b,nextRank] at e
  exact (silent y).trans e

theorem Window.readout (p : Window x t d y) (h : Full (t+1) x.block) (m n : Nat) :
    (turns (input x (d+5^rank t*m)) (t+1)).write=
    (turns (input x (d+5^rank t*n)) (t+1)).write ↔ t%3=2 ∨ m%5=n%5 := by
  rw [turns,turns,p m,p n]
  by_cases e : t%3=2
  · have a := (p.quiet h).mpr e
    rw [quietTurn _ a,quietTurn _ a]
    exact ⟨fun _ => Or.inl e,fun _ => rfl⟩
  have a : Fires y 0 := ⟨fun _ l => False.elim (by omega),fun c => e ((p.quiet h).mp c)⟩
  exact ⟨fun z => Or.inr ((a.distinct m n).mp z),
    fun z => (a.distinct m n).mpr (z.resolve_left e)⟩

theorem Window.burst (p : Window x t d y) (h : Full (t+1) x.block) (e : t%3≠2) (m : Nat) :
    m≤threes (turns (input x (d+5^rank t*m)) t).ones := by
  have a : Fires y 0 := ⟨fun _ l => False.elim (by omega),fun c => e ((p.quiet h).mp c)⟩
  rw [p m]
  exact cost a m

theorem regular {T : Nat} (h : Saturated T x.block) (l : t<T) (d m n : Nat) :
    (turns (input x (d+5^rank t*m)) (t+1)).write=
    (turns (input x (d+5^rank t*n)) (t+1)).write ↔ t%3=2 ∨ m%5=n%5 := by
  obtain ⟨y,p⟩ := affine x t d
  exact Window.readout p (h _ l) m n

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
