import Rule30.QuickJumpMark
import Rule30.Locality

/-!
The words at the receiver are active instructions. The first NAND
answer occupies cell 2 at tick 3, is duplicated four ticks later,
and is read on cells 3 and 4 by the next instruction. The same cycle
occurs with either choice of an intervention on the latch at tick 3.
All timings here are relative to the one stationary report.
-/
namespace Rule30.Quick.Seven.Jump
open Return (Safe)
open Dispatch
open Pace (gap clocked Computes answer)

structure Cycle (z : Row) (b : Bool) : Prop where
  copy1 : run z 4 1=b
  copy2 : run z 4 2=b
  first : run z (wait b) 3=b
  second : run z (wait b) 4=b
  gate : Computes (run z (wait b))
  out1 : run z (wait b+7) 1=(!b)
  out2 : run z (wait b+7) 2=(!b)
  exact : ∀ t, t≤21 → (clocked.fires (run z t) ↔ t=wait b ∨ t=21)

structure Branch (z : Row) (b : Bool) : Prop where
  gate : Computes z
  latch : run z 3 2=b
  actual : Cycle (run z 3) b
  comparison : ∀ v : Bool, Cycle (put (run z 3) v) v
  exact : ∀ t, 0<t → t≤24 → (clocked.fires (run z t) ↔ t=gap b ∨ t=24)

private def Matches (u v : Row) (n : Nat) := ∀ i, -6-(n:Int)≤i → u i=v i

variable {u v : Row} {n : Nat} {x : Nat} {b : Bool}

private theorem Matches.advance (m : Matches u v n) (t : Nat) (l : t≤n) :
    Matches (run u t) (run v t) (n-t) := by
  intro i li
  apply light_cone
  intro j lo _
  exact m _ (by omega)

private theorem Matches.read (m : Matches u v n) (t : Nat) (l : t≤n) (i : Int) (li : -6≤i) :
    run u t i=run v t i := m.advance t l _ (by omega)

private theorem Matches.detector (m : Matches u v n) (d : Detector) (a : -6≤d.start)
    (t : Nat) (l : t≤n) : d.fires (run u t) ↔ d.fires (run v t) := by
  exact forall_congr' fun j => by rw [m.read t l _ (by omega)]

private theorem Matches.compute (m : Matches u v n) (c : Computes v)
    (l : gap (answer v)≤n) : Computes u := by
  have a : answer u=answer v := by rw [answer,answer,m 3 (by omega),m 4 (by omega)]
  have r := (Pace.positive (answer v)).1
  unfold Computes
  rw [a,m 2 (by omega),m.detector _ (by change (-6:Int)≤0;decide) 6 (by omega),
    m.read 7 (by omega) 1 (by decide),m.read 7 (by omega) 2 (by decide)]
  refine ⟨(m.detector clocked (by decide) 0 (by omega)).mpr c.1,c.2.1,
    c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,?_⟩
  intro t ht h
  exact (m.detector clocked (by decide) t (by omega)).trans (c.2.2.2.2.2 t ht h)

private theorem Matches.poke (m : Matches u v n) (w : Bool) :
    Matches (put u w) (put v w) n := by
  intro i l
  rw [put,put,m _ l]

private theorem cycle (m : Matches u v 21) (a : Echo v b) : Cycle u b := by
  have r : wait b≤13 := by cases b <;> decide
  have w : answer (run v (wait b))=(!b) := by rw [answer,a.left,a.right,nand,Bool.and_self]
  refine ⟨(m.read 4 (by decide) 1 (by decide)).trans a.loaded.1,
    (m.read 4 (by decide) 2 (by decide)).trans a.loaded.2.1,
    (m.read _ (by omega) 3 (by decide)).trans a.left,
    (m.read _ (by omega) 4 (by decide)).trans a.right,
    (m.advance _ (by omega)).compute a.second ?_,
    (m.read _ (by omega) 1 (by decide)).trans a.out1,
    (m.read _ (by omega) 2 (by decide)).trans a.out2,?_⟩
  · rw [w];have := total b;omega
  intro t h
  exact (m.detector clocked (by decide) t h).trans (a.exact _ h)

theorem branch (h : Safe x) (u : Feed.First (Return.start x) 5 b) :
    Branch (run (start x) 5) b := by
  have m : Matches (run (start x) 5) (run (Return.start x) 5) 24 :=
    fun i l => window h 30 5 (by decide) _ (by omega)
  have a : nand (!b) true=b := by cases b <;> rfl
  have z := u.loop
  have p := z.again.2
  unfold Feedback at z
  rw [a] at z p
  have s : Matches (run (run (start x) 5) 3) (run (run (Return.start x) 5) 3) 21 :=
    m.advance 3 (by decide)
  exact ⟨m.compute z.2.1 (by unfold gap;split <;> decide),
    (s 2 (by decide)).trans (z.2.2 rfl).1,cycle s z.1,
    fun v => cycle (s.poke v) ((z.2.2 rfl).2 v),
    fun t ht l => (m.detector clocked (by decide) t l).trans (p _ ht l)⟩

end Rule30.Quick.Seven.Jump
