import Rule30.ForwardLoomPostingBatch

/-! Consequences of the same one-cell edit at all intervening
writes and at the future head. The alarm itself has no reader. -/
namespace Rule30.SparseTag.Posting
open Offset (raw central chosen)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open ForwardLoom.Scale (detector)

variable (d m n : Nat)

theorem through (h : chosen m n) (p v : Line) (a : Token)
    (e : Books.tail (Offset.fields m n)=p++a::v) :
    let c := clock d m n true
    let w := raw (d+1) m n true
    let k := position d (Offset.fields m n) p a
    let t := elapsed program w k
    let s := state program w k
    Wrote s a ∧ age d (central (m+n))≤t ∧
    c.parse (c.row t) (3*k) s.tape=true ∧ c.parse (altered d m n true t) (3*k) s.tape=false ∧
    ∃ g,0<g ∧ (∀ l,c.RawMove (Rotor.Front.Pair.Compass.Queue.Fast.shape program) (c.row t) l ↔ l=g) ∧
      t+g=elapsed program w (k+1) ∧ c.State (CTS.next s) (t+g) := by
  obtain ⟨l,f⟩ := within d (Offset.fields m n) p v a e
  have g := moving d m n true (position d (Offset.fields m n) p a)
    (fun i q => (Select.before (d+1) (Offset.fields m n) true).live i (by unfold Select.index;omega))
  have u := retained d m n h l (by unfold Select.index;omega)
  obtain ⟨t,x,y,j,r,_,z⟩ := u
  refine ⟨produce d (Offset.fields m n) true p v a e,t,g.2.1,?_,g.2.2⟩
  dsimp only
  rw [r]
  exact z _ x y (by omega)

theorem spanCount :
    let x := Offset.fields m n
    Select.index (d+1) x=ready d x+(56*(m+n)+62) ∧
      (Books.tail x).length=4*(m+n)+3 := by
  dsimp only
  rw [(times d (Offset.fields m n)).2.2.1,Books.tail,List.length_append,
    pending,out,List.length_append,List.length_append,lineSize,lineSize,
    show Lift.space (Books.tail (Offset.fields m n))=
      Lift.raise 1 (Books.tail (Offset.fields m n)) from rfl,Lift.width,
    Books.tail,List.length_append,show Select.lead.length=2 from rfl,Offset.frameCount]
  simp [Offset.width];omega

theorem diagnostic (h : chosen m n) :
    let w := raw (d+1) m n true
    let c := clock d m n true
    let j := Select.index (d+1) (Offset.fields m n)
    let s := state program w j
    let z := elapsed program w j
    c.parse (c.row z) (3*j) s.tape=true ∧ s.tape.head?=some true ∧
    (∀ k v,c.parse (altered d m n true z) k (true::v)=false) ∧
    (detector.eventually (start d m n true) ↔ m=n+1) ∧
    (detector.eventually (edit d m n true) ↔ m=n) := by
  have g := moving d m n true _ (Select.before (d+1) (Offset.fields m n) true).live
  refine ⟨g.2.1,Select.head ..,noHigh d m n h,?_,?_⟩
  · rw [result]
    unfold chosen at h
    simp;omega
  rw [intervention]
  unfold chosen at h
  simp;omega

theorem nonregular : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
    (fun w => detector.eventually (code.row w)) := by
  apply Offset.nonregular 1
  intro i j
  rw [show 1=0+1 from rfl,detects,Offset.detects]

end Rule30.SparseTag.Posting
