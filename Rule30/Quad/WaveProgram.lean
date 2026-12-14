import Rule30.Quad.WaveLoad

/-! One finite patch can specify a finite list of disjoint,
independently chosen inputs at different register precisions.
Every requested reaction repeats on a common clock. Unboundedly
many more taps are present outside the compiled patch. -/
namespace Rule30.Quad.Wave
open Ruler

namespace Tape

abbrev Request := Nat × Bits

def next (e : Tape) := e.width+756

def append (e : Tape) (v : Request) := e.load e.next v.1 v.2

def compile (e : Tape) (r : List Request) := r.foldl append e

theorem nil (e : Tape) : e.compile []=e := rfl

theorem more (e : Tape) (m : Nat) (s : Bits) (r : List Request) :
    e.compile ((m,s)::r)=(e.load e.next m s).compile r := by rw [compile,compile,List.foldl_cons];rfl

theorem step_width (e : Tape) (m : Nat) (s : Bits) :
    e.next+4≤(e.load e.next m s).next ∧
      e.tap e.next-3≥ -((e.load e.next m s).width:Int) := by
  have := e.below e.next
  simp only [next,load] at *
  omega

theorem larger (e : Tape) (r : List Request) : e.next≤(e.compile r).next := by
  induction r generalizing e with
  | nil => rw [nil];omega
  | cons v r ih =>
    obtain ⟨m,s⟩ := v
    rw [more]
    have := (step_width e m s).1
    have := ih (e.load e.next m s)
    omega

/-- Adding gates preserves the entire existing finite patch
and the infinite upper region, at all subsequent ticks. -/
theorem preserves (e : Tape) (r : List Request) (t : Nat) :
    ∀ k≥ -(e.width:Int),frame (e.compile r).row t k=frame e.row t k := by
  induction r generalizing e with
  | nil => intro k hk;rw [nil]
  | cons v r ih =>
    obtain ⟨m,s⟩ := v
    rw [more]
    intro k hk
    rw [ih _ _ (by simp only [load];omega)]
    apply same (a:=-(e.width:Int)) _ _ _ hk
    intro l hl
    exact e.load_high e.next m s _ (by have := e.below e.next;unfold next at *;omega)

def Contains (e : Tape) : Nat → List Request → Prop
  | _,[] => True
  | a,(m,s)::r => ∃ i, a≤i ∧ i≤e.next ∧ e.Ready i m s ∧ e.Contains (i+4) r

/-- Four ranks of separation suffice for physically disjoint
four-site records. -/
theorem separate (e : Tape) {i k : Nat} (h : i+4≤k) :
    e.tap k<e.tap i-3 := by
  have := e.descending (n:=i+1+1+1+1) h
  have := e.grows i
  have := e.grows (i+1)
  have := e.grows (i+1+1)
  have := e.grows (i+1+1+1)
  omega

theorem compiled (e : Tape) (r : List Request) (a : Nat) (h : a≤e.next) :
    (e.compile r).Contains a r := by
  induction r generalizing e a with
  | nil => trivial
  | cons v r ih =>
    obtain ⟨m,s⟩ := v
    rw [more,Contains]
    let f := e.load e.next m s
    obtain ⟨largerNext,contained⟩ := e.step_width m s
    refine ⟨e.next,h,?_,?_,ih f _ largerNext⟩
    · have := f.larger r
      unfold f at *
      omega
    apply (e.loaded (i:=e.next) (Nat.le_refl _) m s).keep
    intro k hk
    rw [e.load_tap m s (Nat.le_refl _)] at hk
    have z := f.preserves r 0 k (by unfold f;omega)
    rwa [origin,origin] at z

/-- A common period for every reaction in a compiled list.
The offsets are the original sample times, possibly very large. -/
theorem together {e : Tape} {i m : Nat} {s : Bits}
    (h : e.Ready i m s) (a : i≤e.next) (n : Nat) :
    let x := frame e.row (e.sample i m+period e.next*16*n)
    let j := e.tap i
    cells x j=s ∧ cells (frame x 130) j=s.write ∧
      cells (frame x 212) j=s.write.route ∧ cells (frame x 250) j=s.write.send := by
  have g : period e.next=period i*2^(e.next-i) := by
    rw [period,period,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le a]
  have p : e.sample i m+period e.next*16*n=e.sample i (m+16*(2^(e.next-i)*n)) := by
    rw [sample,sample,g,Nat.mul_add,Nat.add_assoc,
      Nat.mul_assoc (period i) (2^(e.next-i)),Nat.mul_comm (2^(e.next-i)) 16]
    simp only [Nat.mul_assoc]
  rw [p]
  exact h.reaction _

/-- The leading gate and its computed first address coexist
with every member of the compiled list. -/
theorem combined (s : Bits) (w : List Bool) (r : List Request) :
    let f := (start s w).compile r
    Track f.row (-1) .lead 1024 ∧ cells f.row (-1)=s ∧
      (f.tap 1= -4 ↔ s.b≠s.a) ∧ f.Contains (start s w).next r := by
  let e := start s w
  let f := e.compile r
  have eq : ∀ k≥ -(e.width:Int), f.row k=e.row k := by
    have g := e.preserves r 0
    rwa [origin,origin] at g
  have bound : 4≤e.width := by simp [e,start]
  have g : Track f.row (-1) .lead 1024 := (lead s w).keep fun k hk => eq k (by omega)
  have v : cells f.row (-1)=s := by
    have a := cells_eq (j:=-1) (y:=f.row) (x:=e.row) (fun k hk => eq k (by omega)) 0
    rw [origin,origin] at a
    exact a.trans (seed_bits s w)
  refine ⟨g,v,?_,e.compiled r _ (Nat.le_refl _)⟩
  have a := (g.locate (f.edge 1)).2
  rw [←congrArg Bits.b v,←congrArg Bits.a v]
  exact a

end Tape
end Rule30.Quad.Wave
