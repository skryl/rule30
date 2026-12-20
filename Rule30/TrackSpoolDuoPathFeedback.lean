import Rule30.TrackSpoolDuoPathHigh

/-! Edit the raw T−5 cell of any occupied high in the first
instruction's left-bank output. On the same eastern strip this
reverses the next decision, with the first decision unchanged.
It is a separate experiment from the western detector edit. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
open Quad.Cut (Changed)
set_option Elab.async false
set_option maxHeartbeats 150000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)

def replay (x : Row) (z : Int) (m k : Nat) :=
  let j := date p q m 1+1
  run (Quad.Cut.edit x j z k) (date p q m 2-j)

theorem support (x : Row) (z : Int) (j k : Nat) (i : Int) :
    Quad.Cut.edit x j z k i≠run x j i ↔ i=z-↑k+↑j := by
  simp only [Quad.Cut.edit,Window.setAt,Cross.raw]
  by_cases h : i=z-↑k+↑j <;> simp [h]

theorem timing (x : Row) (z : Int) (v : Tape n) (g : Bool) (r : Nat) :
    replay p q x z v.length ((header p q g v).length+r)=trial p q g v x z r := by
  let e := extent p q v.length+1
  have a : date p q v.length 1+1=Quad.Cut.age true e := rfl
  have b : date p q v.length 2=Quad.date (e+1) := rfl
  have h : date p q v.length 2-(date p q v.length 1+1)=Quad.Cut.wait true e := by
    rw [b,a,←Strike.timing,Nat.add_sub_cancel_left]
  simp only [replay,h]
  simp only [a,trial,Strike.edited,e]

variable {p q} {x : Row} {z : Int} {u v : Twin.Bank}
    {s : Two.Config (Fin n)} {i r : Nat}

theorem original (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    let m := (symbols s.pc u v).length
    decision p s.pc z m u.length (run x (date p s.pc m 2))=Pair.pairValue p s :=
  decoded d a l h 2

theorem edited (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s))
    (k : Changed true zero (record p s.pc (tested p s) (left s.pc u)) r
      (scan (gateAt p s.pc (tested p s)) zero (left s.pc u)))
    (b : r<(record p s.pc (tested p s) (left s.pc u)).length) :
    let w := symbols s.pc u v
    let y := trial p s.pc (tested p s) w x z r
    decision p s.pc z w.length u.length y=Pair.changed (Pair.pairValue p s) := by
  have c : scan (gateAt p s.pc (tested p s)) zero (left s.pc u)=Pair.pairValue p s :=
    entry p s a l h
  have g := original d a l h
  dsimp only at g ⊢
  rw [split] at d g ⊢
  unfold tail at d g ⊢
  rw [←sizeLeft s.pc u] at g ⊢
  rw [←c]
  exact changed d k b (congrArg Q.lo c) (congrArg Q.lo g)

theorem causal (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s))
    (b : (image p s.pc x z (symbols s.pc u v).length u.length u.length)[i]?=some true) :
    let w := symbols s.pc u v
    let m := w.length
    let j := date p s.pc m 1+1
    let j' := date p s.pc m 2
    ∃r,HighAt p s.pc (tested p s) (left s.pc u) i r ∧
      let k := (header p s.pc (tested p s) w).length+r
      let y := replay p s.pc x z m k
      run x j (z-↑k+↑j)=true ∧
      (∀d,Quad.Cut.edit x j z k d≠run x j d ↔ d=z-↑k+↑j) ∧
      decision p s.pc z m u.length (run x j')=Pair.pairValue p s ∧
      decision p s.pc z m u.length y=Pair.changed (Pair.pairValue p s) := by
  rw [(seen d a l h).2.1] at b
  obtain ⟨r,e⟩ := found b
  have f := d
  rw [split] at f
  obtain ⟨y,k,t⟩ := lit f e
  rw [←split] at y
  refine ⟨r,e,?_⟩
  dsimp only
  rw [timing]
  exact ⟨y,support _ _ _ _,original d a l h,edited d a l h k t⟩

end Rule30.TrackSpool.Duo.Twins.Path.Hit
