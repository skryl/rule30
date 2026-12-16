import Rule30.CopperGuardTwoBoard

/-!
The Canal receiver listens from tick zero, with a constant column,
sender site, capture tick and initial footprint for the entire width.
The one capture date is still arranged in advance. This program has
a decidable stopping set.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Mask (tape)
open Queue.Tower.Sentry.Canal
open Repetition

def site (k D : Nat) := Copper.arrival prog k D-41*↑(Copper.raw prog D+1)
def row (k D : Nat) (v : Word) := Copper.place (cut k D v) (site k D)

theorem signal (k D : Nat) (v : Word) :
    let b := q.after (q.deck 0 v) D (q.tap k)
    let x := row k D v
    Lower x 0 5 ∧
    (∀ i, Queue.stop prog-site k D<i → x i=false) ∧
    run (cut k D v) (Copper.raw prog D) (Copper.arrival prog k D+31)=b ∧
    (Failed (run x) 0 ↔ b=false) := by
  let T := Copper.raw prog D
  let x := cut k D v
  let r := q.tap k
  let d := Copper.arrival prog k D
  have a : Coupler.Panel (run x T) d := (Copper.fit _ _ _).1
  have c : run x T (d+31)=q.after (q.deck 0 v) D r := (Copper.fit _ _ _).2
  have l := (Copper.rewound a.1).west
  rw [show d-41*↑T-41=site k D by unfold site d T;omega] at l
  refine ⟨?_,?_,c,?_⟩
  · intro i
    rw [row,Copper.place,show site k D+(0-↑i)=site k D-↑i by omega]
    exact l i
  · intro i e
    have h : Queue.stop prog<site k D+i := by omega
    have u : q.tap k≤site k D+i := by
      have z := q.geometry k
      have v : q.source= -2 := rfl
      unfold Queue.stop at h
      omega
    rw [row,Copper.place,cut,Copper.plug,Copper.upper _ _ _ _ _ u]
    exact Queue.outside prog v _ (.inr h)
  exact (Copper.centered _ _).trans
    ((Copper.inTime a (Copper.clean a.1 (Nat.lt_succ_self _))).trans (by rw [c]))

theorem masked (w u : Word) (p : true∈u) :
    true∈tape w u ↔ true∈w :=
  Queue.Mask.present ((Queue.Mask.positive (Nat.pow_pos (by decide)) u).mpr p)

def Wins (m : Nat) (u : Word) (D : Nat) :=
  let n := m*u.length
  let k := rank n
  true∈u ∧ deadline n+2^k≤D ∧ ∀ w : Word, w.length=m →
    let z := tape w u
    let v := data z
    let x := row k D v
    let y := cut k D v
    let s := sender k D v
    Lower x 0 5 ∧ (∀ i, Queue.stop prog-site k D<i → x i=false) ∧
    (Failed (run x) 0 ↔ Halts CTS.next CTS.halted (CTS.initial prog v)) ∧
    (Failed (run x) 0 ↔ true∉w) ∧
    run y (Copper.raw prog D) (Copper.arrival prog k D+31)=vote w ∧
    Copper.Retains q k y (q.deck 0 v) ∧
    ∃ a, Reached s z a ∧
      q.after y a=s.deck (head n) (output z) ∧
      q.after y (a+2^head n) (q.tap k)=(!vote w) ∧
      q.after y (a+2^head n+2^k) (q.tap k)=vote w ∧
      a+2^head n+2^k≤D

theorem common (m : Nat) (e : 0<m) : ∃ u D, Wins m u D := by
  obtain ⟨u,D,p,l,h⟩ := chooseOn m e
  let n := m*u.length
  let k := rank n
  refine ⟨u,D,p,l,fun w b => ?_⟩
  let z := tape w u
  let v := data z
  have len : z.length=n := by unfold z n;rw [Queue.Mask.size,b]
  have yes : vote z=vote w := by simp [vote,z,masked _ _ p]
  obtain ⟨f,t,c,a⟩ := signal k D v
  rw [h w b,show vote w=false ↔ true∉w by simp [vote]] at a
  rw [h w b] at c
  refine ⟨f,t,a.trans ?_,a,c,retained k D v,?_⟩
  · rw [stops,masked _ _ p]
  obtain ⟨j,y,j1,j2,j3⟩ := read z D
  rw [len] at y j1
  rw [len,yes] at j2 j3
  have late := y.2.2.2
  rw [len] at late
  exact ⟨j,y,j1,j2,j3,Nat.le_trans (Nat.add_le_add_right late _) l⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
