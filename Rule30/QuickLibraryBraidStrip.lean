import Rule30.QuickLibraryBraidGate

/-!
A strip of any finite length moves to the right, one site per tick.
The two rays entering the top are the two rays emitted at the foot.
This includes the zero-length strip.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet

def foot (j : Int) (n : Nat) := j-274*↑n

def skip (s : Tape) (n : Nat) : Tape := fun i => s (n+i)

def Strip (x : Row) (j : Int) (s : Tape) (p n : Nat) :=
  ∀ i<n, Has x (foot j (i+1)) 274 (frame (s i) p)

def Guard (x : Row) (j : Int) (p t : Nat) :=
  ∀ i<t, Has (run x i) (j+↑i) 2 (edge (p+i))

variable {x : Row} {j : Int} {s : Tape} {p q n m t u : Nat}

theorem Guard.phase (h : Guard x j p t) (eq : p%12=q%12) : Guard x j q t := by
  intro i hi
  rw [edge_mod (q:=p+i) (by omega)]
  exact h i hi

theorem Guard.concat (h : Guard x j p t)
    (g : Guard (run x t) (j+↑t) (p+t) u) : Guard x j p (t+u) := by
  intro i hi
  by_cases a : i<t
  · exact h _ a
  have v := g (i-t) (by omega)
  rw [←run_add,show t+(i-t)=i by omega,show p+t+(i-t)=p+i by omega,
    show j+↑t+↑(i-t)=j+↑i by omega] at v
  exact v

theorem Strip.phase (h : Strip x j s p n) (eq : p%12=q%12) : Strip x j s q n := by
  intro i hi
  rw [frame_mod _ (Eq.symm eq)]
  exact h i hi

theorem Strip.take (h : Strip x j s p n) (le : m≤n) : Strip x j s p m :=
  fun i hi => h i (by omega)

theorem Strip.head (h : Strip x j s p n) (pos : 0<n) :
    Has x (j-274) 274 (frame (s 0) p) := by
  have a := h 0 pos
  rw [show foot j (0+1)=j-274 by unfold foot;omega] at a
  exact a

theorem Strip.tail (h : Strip x j s p n) : Strip x (j-274) (skip s 1) p (n-1) := by
  intro i hi
  rw [skip,show foot (j-274) (i+1)=foot j (1+i+1) by unfold foot;omega]
  exact h _ (by omega)

theorem Strip.lower (h : Strip x j s p n) (q : Has x j 2 (edge p)) :
    Has x (foot j n) 2 (edge p) := by
  cases n with
  | zero => simpa [foot] using q
  | succ n => exact boundary (h n (by omega))

theorem Strip.step (h : Strip x j s p n) (q : Has x j 2 (edge p)) :
    Strip (Rule30.step x) (j+1) s (p+1) n := by
  intro i hi
  rw [show foot (j+1) (i+1)=foot j (i+1)+1 by unfold foot;omega]
  apply transport (h i hi)
  cases i with
  | zero =>
    rw [show foot j (0+1)+274=j by unfold foot;omega]
    exact q
  | succ i =>
    rw [show foot j (i+1+1)+274=foot j (i+1) by unfold foot;omega]
    exact boundary (h i (by omega))

theorem Strip.after (h : Strip x j s p n) (g : Guard x j p t) :
    Strip (run x t) (j+↑t) s (p+t) n := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [run,show j+↑(t+1:Nat)=j+↑t+1 by omega,show p+(t+1)=p+t+1 by omega]
    exact (ih (fun i hi => g _ (by omega))).step (g t (by omega))

theorem Strip.guard (h : Strip x j s p n) (g : Guard x j p t) :
    Guard x (foot j n) p t := by
  intro i hi
  have u := h.after (t:=i) (fun k hk => g _ (by omega))
  rw [show foot j n+↑i=foot (j+↑i) n by unfold foot;omega]
  exact u.lower (g i hi)

end Rule30.Quick.Seven.Library.Braid
