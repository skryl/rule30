import Rule30.Cook

/-!
On a finite patch with periodic tails the existential spatial position
can be eliminated by a finite search. This holds also for a temporal
word that continues into later rows.
-/
namespace Rule30.Cook.Marker
open Edges
variable (m : Marker) (e : Encoding) (w : List Bool)

def lo (t : Nat) : Int := e.start w - t - m.word.length
def hi (t : Nat) : Int := e.start w + (e.data w).length + t + m.word.length

theorem west (t : Nat) {i : Int} (a : i≤m.lo e w t) :
    m.present (e.row w) t (i-e.left.bits.length) ↔ m.present (e.row w) t i := by
  unfold present observes
  apply forall_congr'
  intro k
  let s := t+m.dt k
  let j := (e.start w-1-↑s-(i+↑(m.dx k))).toNat
  have h := m.short k
  unfold lo at a
  have g : leftGap e w (e.start w-1) ≤ j := by unfold leftGap;omega
  have r := periodic_left e w (e.start w-1) 0 s j g
  simp only [view] at r
  have p : e.start w-1-s-(j+e.left.bits.length:Nat)=i-e.left.bits.length+m.dx k := by
    unfold j s;omega
  have q : e.start w-1-s-j=i+m.dx k := by unfold j s;omega
  rw [p,q] at r
  exact iff_of_eq (congrArg (fun b => b=m.word.get k) r)

theorem east (t : Nat) {i : Int} (a : m.hi e w t≤i) :
    m.present (e.row w) t (i+e.right.bits.length) ↔ m.present (e.row w) t i := by
  unfold present observes
  apply forall_congr'
  intro k
  let b := e.start w+(e.data w).length
  let s := t+m.dt k
  let j := (i+↑(m.dx k)-b-↑s).toNat
  have h := m.short k
  unfold hi at a
  have g : rightGap e w b ≤ j := by unfold rightGap b;omega
  have r := periodic_right e w 0 b s j g
  simp only [view] at r
  have p : b+s+(j+e.right.bits.length:Nat)=i+e.right.bits.length+m.dx k := by
    unfold j b s;omega
  have q : b+s+j=i+m.dx k := by unfold j b s;omega
  rw [p,q] at r
  exact iff_of_eq (congrArg (fun b => b=m.word.get k) r)

def start (t : Nat) := m.lo e w t - e.left.bits.length
def stop (t : Nat) := m.hi e w t + e.right.bits.length

/-- One full exterior period on each side suffices, even for a word
straddling the undisturbed background and the growing cone. -/
theorem bounded (t : Nat) (i : Int) (h : m.present (e.row w) t i) :
    ∃ j, m.start e w t≤j ∧ j≤m.stop e w t ∧ m.present (e.row w) t j := by
  have l := e.left.positive
  have r := e.right.positive
  have o : m.lo e w t≤m.hi e w t := by unfold lo hi;omega
  suffices ∀ n : Nat, ∀ j : Int, (m.lo e w t-j).toNat+(j-m.hi e w t).toNat ≤ n →
      m.present (e.row w) t j →
      ∃ x, m.start e w t≤x ∧ x≤m.stop e w t ∧ m.present (e.row w) t x from
    this _ i (Nat.le_refl _) h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j u f
    unfold start stop
    by_cases a : j < m.lo e w t - e.left.bits.length
    · have g := (m.west e w t (i:=j+e.left.bits.length) (by omega)).mp
      rw [Int.add_sub_cancel] at g
      exact ih (n-1) (by omega) _ (by omega) (g f)
    by_cases b : m.hi e w t+e.right.bits.length < j
    · have g := (m.east e w t (i:=j-e.right.bits.length) (by omega)).mp
      rw [Int.sub_add_cancel] at g
      exact ih (n-1) (by omega) _ (by omega) (g f)
    exact ⟨j,by omega,by omega,f⟩

def width (t : Nat) := (m.stop e w t - m.start e w t).toNat+1

def testAt (x : Row) (t : Nat) (i : Int) : Bool :=
  decide (∀ k : Fin m.word.length, run x (t+m.dt k) (i+m.dx k) = m.word.get k)

def search (t : Nat) : Bool :=
  (List.range (m.width e w t)).any fun k => m.testAt (e.row w) t (m.start e w t+k)

theorem correct (t : Nat) :
    m.search e w t=true ↔ ∃ i, m.present (e.row w) t i := by
  simp only [search,List.any_eq_true,List.mem_range,testAt,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨m.start e w t+i,h⟩
  rintro ⟨i,h⟩
  obtain ⟨j,a,b,f⟩ := m.bounded e w t i h
  refine ⟨(j-m.start e w t).toNat,by unfold width;omega,?_⟩
  change m.present (e.row w) t (m.start e w t+↑(j-m.start e w t).toNat)
  rwa [show m.start e w t+↑(j-m.start e w t).toNat=j by omega]

theorem reach :
    m.eventually (e.row w) ↔ ∃ t, m.search e w t=true :=
  exists_congr fun t => (m.correct e w t).symm

end Rule30.Cook.Marker
