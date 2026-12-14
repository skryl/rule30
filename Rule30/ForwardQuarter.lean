import Rule30.ForwardQuarterProgram

/-!
An unbounded sequence of recurring conditional writes on one
Rule 30 orbit. Each 1–3 tick answer is exactly the following load.
Every second answer is used directly as the next stage's source,
a changing bit. Ordinary observations and isolated edits are
separated. The lower choices are a recoding of a single clock.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (rays actual Edge flipSite)

def sample (z : Row) (i k t : Nat) := rays z (period i*k+t)

def Operation (s : Nat → Nat) (x : Tape) (z : Row) (i k : Nat) :=
  let r := s i
  let u := s (i+1)
  let b := emitted s x i
  let d := plan s x i
  let j := site x (period i) u d
  let y := sample z i k
  let n := sample z i (k+1)
  let q := y b r ^^ code x r u b d
  let w := y d.finish
  let f := dest w u
  let t := wait w u
  (j=u-1 ∨ j=u-2) ∧ q=(y d.read j ^^ sign x u d) ∧
  w u=(y d.load u ^^ q) ∧ n d.load u=w u ∧ n b r=(!y b r) ∧
  (f=u+1 ∨ f=u+2) ∧ (t=1 ∨ t=2) ∧ y (d.finish+t) f=(w f ^^ w u)

def Transfer (s : Nat → Nat) (x : Tape) (z : Row) (i k : Nat) :=
  let r := s (i+1)
  let b := emitted s x (i+1)
  let w := sample z i (2*k) (plan s x i).finish r
  let y := sample z (i+1) k
  let d := plan s x (i+1)
  w=y b r ∧ sample z (i+1) (k+1) b r=(!w) ∧
    y d.finish (s (i+2))=(y d.load (s (i+2)) ^^ (w ^^ code x r (s (i+2)) b d))

def Comparisons (s : Nat → Nat) (x : Tape) (z : Row) (i k : Nat) :=
  let u := s (i+1)
  let d := plan s x i
  let j := site x (period i) u d
  let v := sample z i k d.read
  let w := sample z i k d.finish
  let a := flipSite w u
  let f := dest w u
  let t := wait w u
  (v j=false → steps (flipSite v j) (d.finish-d.read) u=(!w u)) ∧
  dest a u=f ∧ wait a u=t ∧
  steps a t f=(!sample z i k (d.finish+t) f) ∧
  steps a (d.load+period i-d.finish) u=(!sample z i (k+1) d.load u)

def Runs (s : Nat → Nat) (x : Tape) (z : Row) :=
  ∀ i, let d := plan s x i
       i+10≤s i ∧ s i<s (i+1) ∧
       3*i≤emitted s x i ∧ emitted s x i+2≤d.load ∧
       d.load≤d.read ∧ d.read<d.finish ∧ d.finish≤d.load+3 ∧
       d.finish+2<d.load+period i ∧
       (∀ k, Operation s x z i k ∧ Transfer s x z i k ∧ Comparisons s x z i k) ∧
       ∀ k a v, ∃ j<4,
         sample z i (k+j) (emitted s x i) (s i)=a ∧
         sample z i (k+j) d.load (s (i+1))=v

variable {s : Nat → Nat} {x : Tape} {f : Nat}

theorem physical (x : Tape) (i k t : Nat) :
    sample (row x) i k t=steps (visit x (period i) k) t := by
  rw [sample,actual,steps_add]
  rfl

theorem shifted (x : Tape) (t n : Nat) :
    rays (row (rays (row x) t)) n=rays (row x) (t+n) := by
  rw [actual,actual,actual,steps_add]

theorem operation (h : Scale s x) (i k : Nat) : Operation s x (row x) i k := by
  have g := h.stage i
  have a := g.execute k
  let z := steps (visit x (period i) k) (plan s x i).finish
  have m := read z (Nat.le_trans (by decide) g.target.room)
  unfold Operation
  simp only [physical]
  rw [steps_add _ (plan s x i).finish]
  exact ⟨g.control.1,a.1,a.2.1,a.2.2.1,a.2.2.2.1,m⟩

theorem transfer (h : Scale s x) (i k : Nat) : Transfer s x (row x) i k := by
  have f := h.handoff i k
  have j := ((h.stage (i+1)).execute k).2.1
  rw [←f.1] at j
  unfold Transfer
  simp only [physical]
  exact ⟨f.1,f.2.1,j⟩

theorem comparisons (h : Scale s x) (i k : Nat) : Comparisons s x (row x) i k := by
  have g := h.stage i
  have a := g.execute k
  let y := visit x (period i) k
  let z := steps y (plan s x i).finish
  have m := edited z (Nat.le_trans (by decide) g.target.room)
  have l := (g.repeat k).readback (by have := positive i;omega)
  unfold Comparisons
  simp only [physical]
  rw [steps_add _ (plan s x i).finish,visit_next]
  exact ⟨a.2.2.2.2,m.1,m.2.1,m.2.2.1,l.2.2.2⟩

theorem runs (h : Scale s x) : Runs s x (row x) := by
  intro i
  obtain ⟨a,b,c,d,e,_⟩ := h.chronology i
  refine ⟨h.unbounded i,h.grow i,h.late i,a,b,c,d,e,
    fun k => ⟨operation h i k,transfer h i k,comparisons h i k⟩,?_⟩
  intro k v w
  simp only [physical]
  exact (h.stage i).four k v w

theorem growing (h : Edge x f) : Runs (marker x f) x (row x) := runs (scale h)

theorem initialized (h : Edge x f) (g : Nat → Kind) (v : Tape) (n : Nat) :
    let s := marker x f
    let y := program s x g v n
    encode s x g v n<2^n ∧ Edge y (f+2*(period 0*encode s x g v n)) ∧
    Agree (inspect s y g) v n ∧ Runs s y (row y) :=
  ⟨amount _ _ _ _ _,finite h _ _ _ _,realized (scale h) g v n,runs ((scale h).shift _)⟩

/-- All 2^n words occur exactly once in every consecutive interval
of that many starting phases. A read coordinate may be the raw
source, the literal local control or the hold/toggle decision. -/
theorem enumeration (h : Edge x f) (g : Nat → Kind) (n k : Nat) :
    let s := marker x f
    let z := fun m => rays (row x) (period 0*(k+m))
    (∀ m, Runs s (z m) (row (z m))) ∧
    (∀ v, ∃ m<2^n, Agree (inspect s (z m) g) v n) ∧
    ∀ i j, i<2^n → j<2^n →
      Agree (inspect s (z i) g) (inspect s (z j) g) n → i=j := by
  have a := scale h
  simp only [actual]
  exact ⟨fun m => runs (a.shift _),fun v => a.all g v n k,fun _ _ => a.unique g n k⟩

end Rule30.ForwardQuarter
