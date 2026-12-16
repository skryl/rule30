import Rule30.DoubleRelayBobbinTrackRetryColumnGap

/-! Read the full trit on one site. A first high triggers two later
comparisons with the bare clock. The second comparison is necessary
for empty versus low, and the first comparison is enough for high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

theorem First.unique {x : Row} {i : Int} {a b : Nat} (h : First x i a) (v : First x i b) : a=b := by
  by_cases k : a<b
  · exact False.elim (Bool.false_ne_true ((v.2 a k).symm.trans h.1))
  by_cases l : b<a
  · exact False.elim (Bool.false_ne_true ((h.2 b l).symm.trans v.1))
  omega

variable (q : Panel)

def reach (i : Nat) := (q.distance i-1)/2

def lag (d i : Nat) := q.distance i-2*d

def expected (d i : Nat) := run (q.stream 0) (q.distance i-d) (q.source-↑d)

def compareAt (d i : Nat) (x : Row) (c : Int) (t : Nat) :=
  run x (t+lag q d i) c==expected q d i

def decode (d j : Nat) (x : Row) (c : Int) (t : Nat) : Option Bool :=
  if compareAt q d (j+1) x c t then
    if compareAt q d (j+2) x c t then none else some false
  else some true

def Listen (d j : Nat) (x : Row) (c : Int) (b : Option Bool) :=
  ∃u,First x c u ∧ decode q d j x c u=b

theorem Listen.unique {x : Row} {c : Int} {d j : Nat} {u v : Option Bool}
    (a : Listen q d j x c u) (b : Listen q d j x c v) : u=v := by
  obtain ⟨i,h,rfl⟩ := a
  obtain ⟨p,g,rfl⟩ := b
  rw [h.unique g]

theorem armed {x : Row} {i a d : Nat} (h : q.clear i x=true)
    (l : a≤d) (v : d≤reach q i) : First (run x a) (q.source-↑d) (d-a) := by
  obtain ⟨p,g⟩ := Copper.corridor q _ _ h
  have y := (q.geometry i).1
  have b := initial (d:=d) p (g.short (by unfold reach at v;omega))
  constructor
  · rw [←run_add,Nat.add_sub_of_le l];exact b.1
  intro t r
  rw [←run_add];exact b.2 _ (by omega)

theorem timing {d a i : Nat} (l : a≤d) (v : d≤reach q i) (x : Row) :
    compareAt q d i (run x a) (q.source-↑d) (d-a)=true ↔
      run x (q.distance i-d) (q.source-↑d)=expected q d i := by
  unfold compareAt lag
  have y := (q.geometry i).1
  rw [beq_iff_eq,←run_add,show a+(d-a+(q.distance i-2*d))=q.distance i-d by
    unfold reach at v;omega]

theorem difference {d a j : Nat} {x : Row} (l : a≤d) (v : d≤reach q (j+1))
    (h : collisionAt q (j+2) x) :
    decode q d j (run x a) (q.source-↑d) (d-a)=some false := by
  have b : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  have m : d≤reach q (j+2) := by unfold reach at *;omega
  have f := (timing q l v x).mpr (ahead q h (by unfold reach at v;omega))
  have g := mt (timing q l m x).mp (strike q h (by unfold reach at v;omega))
  simp [decode,f,g]

theorem listen (j r k d a : Nat) (w : Word) (l : a≤d) (v : d≤reach q (j+1)) :
    Listen q d j (run (send q j r k (q.deck j w)) a) (q.source-↑d) w.head? := by
  refine ⟨_,armed q (incoming q j r k w) l v,?_⟩
  have b : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  have m : d≤reach q (j+2) := by unfold reach at *;omega
  have y : d≤q.distance (j+1) := by unfold reach at v;omega
  cases w with
  | nil =>
    have h := vacant q j r k
    have f := (timing q l v _).mpr (east q h (by omega))
    have g := (timing q l m _).mpr (east q h (by omega))
    simp [decode,f,g]
  | cons c u =>
    cases c
    · exact difference q l v (occupied q j r k false u)
    have h : collisionAt q (j+1) _ := occupied q j r k true u
    have f := mt (timing q l v _).mp (strike q h y)
    simp [decode,f]

theorem sharp (j r k d : Nat) (l : d≤q.distance (j+2)) (u : Word) :
    let z := send q j r k (q.deck j [])
    let w := send q j r k (q.deck j (false::u))
    let c := q.source-↑d
    let t := q.distance (j+2)-d
    (∀s,s<t → run z s c=run w s c) ∧ run z t c≠run w t c := by
  intro z w c t
  have h : collisionAt q (j+2) w := occupied q j r k false u
  have g : clearTo q (j+2) z := vacant q j r k
  constructor
  · intro s p
    exact (east q g (by unfold t at p;omega)).trans (ahead q h (by unfold t at p;omega)).symm
  intro p
  exact strike q h l (p.symm.trans (east q g (by unfold t;omega)))

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
