import Rule30.ForwardLoomPostingJourney

/-! The selected sample is the raw launch immediately following
a real production on the same cyclic queue. -/
namespace Rule30.SparseTag.Posting
open Offset (raw central chosen center)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed)

variable (d m n : Nat) (b : Bool)

theorem parse (i : Nat) (v : Bits) :
    let c := clock d m n b
    let x := central (m+n)
    c.parse (c.row (age d x)) (3*i) v=true ↔
      (chosen m n ∧ b=true) ∧ i=ready d x ∧ v=live x := by
  dsimp only
  have h := (bounds d (central (m+n))).1
  have f := (clock d m n b).isolated (w:=raw (d+1) m n b) (j:=ready d (central (m+n))) rfl
    (arrival d (central (m+n)))
    (by rw [Select.length];exact h)
    (by rw [Offset.length,←Offset.representative];exact h)
    i v
  rw [f,Offset.identity]

theorem appended (h : chosen m n) :
    let c := clock d m n true
    let w := raw (d+1) m n true
    let x := Offset.fields m n
    let k := writes d x
    let t := elapsed program w k
    let z := age d (central (m+n))
    let r := (station d m n).point
    state program w k=atPhase 7 (true::pending x) ∧
    c.parse (c.row t) (3*k) (true::pending x)=true ∧
    (∃ g,0<g ∧ (∀ l,c.RawMove (shape program) (c.row t) l ↔ l=g) ∧ t+g=z) ∧
    state program w (k+1)=atPhase 8 (pending x++Select.U) ∧
    c.parse (c.row z) (3*(k+1)) (pending x++Select.U)=true ∧
    run c.x (c.P*z) r=true := by
  let x := Offset.fields m n
  have f := moving d m n true (writes d x)
    (fun u l => (smaller d x true).live u (by unfold ready;omega))
  dsimp only at f ⊢
  rw [raw,head] at f
  obtain ⟨_,p,g,a,z,t,_⟩ := f
  refine ⟨head ..,p,⟨g,a,z,?_⟩,posted ..,?_,?_⟩
  · rw [center m n h,ageEq]
    exact t
  · apply (parse d m n true _ _).mpr
    rw [center m n h]
    exact ⟨⟨h,rfl⟩,rfl,rfl⟩
  rw [(actual d m n true).1]
  change run (start d m n true) (station d m n).ticks _=_
  rw [start,ForwardLoom.Balance.Station.contact,receives d m n true h]

theorem noHigh (h : chosen m n) (i : Nat) (v : Bits) :
    let c := clock d m n true
    let w := raw (d+1) m n true
    let j := Select.index (d+1) (Offset.fields m n)
    let z := elapsed program w j
    c.parse (altered d m n true z) i (true::v)=false := by
  obtain ⟨_,_,_,_,_,_,a⟩ := retained d m n h
    (Nat.le_of_lt (bounds d (Offset.fields m n)).2.1) (Nat.le_refl _)
  exact a i [] v (by simp)

end Rule30.SparseTag.Posting
