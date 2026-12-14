import Rule30.DualLiteral

/-!
A physical three-cell test. Choose either value of each register
and either value of the fresh literal on the same sampled row.
The next two raw cells implement the mixed update. The altered
orbit can be followed for any chosen finite number of updates.
-/
namespace Rule30.Twin.Dual
open RingScan

def Mode.testAt (m : Mode) (p : Program) (s : Pair) (h k : Nat)
    (a b : Bool) (t : Pair) (n : Nat) :=
  atTime (set (replace (view (m.load p k a) s h k) (m.site k) b) (address k) t)
    (tick h (k+n)-tick h k)

variable (m : Mode) (p : Program) (s : Pair) (h k : Nat) (a b : Bool) (t : Pair)

theorem Mode.interval (n i : Nat) (u : i<width h (6*k)) :
    m.testAt p s h k a b t n i=test (m.load p k b) s h k t n i := by
  rw [testAt,test,run_eq _ _,run_eq _ _]
  apply local_steps
  intro j l _
  rw [set,set,m.one p k a b s h j (by omega)]

theorem Mode.check (n : Nat) (u : n≤h+1) :
    ports (m.testAt p s h k a b t n) (address (k+n))=
      eval (shift (m.load p k b) k) t n :=
  (read_ports (enough h k n u) (m.interval _ _ _ _ _ _ _ n)).trans
    (horizon _ _ _ _ _ _ u)

theorem Mode.three :
    ports (m.testAt p s h k a b t 1) (address (k+1))=m.op b t := by
  rw [m.check _ _ _ _ _ _ _ _ (by omega),eval,shift,Nat.add_zero,m.loaded,eval]

theorem Mode.unedited :
    let x := view (m.load p k a) s h k
    ports (view (m.load p k a) s h (k+1)) (address (k+1))=
      m.op (x (m.site k)) (ports x (address k)) := by
  dsimp only
  rw [update,m.present,m.loaded]

theorem select_nand :
    ports (Mode.guard.testAt p s h k a b t 1) (address (k+1))=
      ⟨if b then t.a else !(t.a && t.b),t.b⟩ := Mode.three _ _ _ _ _ _ _ _

theorem Mode.install (x : Tape) (j : Nat) (u : j≠address k+12)
    (v : j≠address k+32) (w : j≠m.site k) :
    set (replace x (m.site k) b) (address k) t j=x j := by
  rw [untouched _ _ _ _ u v,replace,if_neg w]

end Rule30.Twin.Dual
