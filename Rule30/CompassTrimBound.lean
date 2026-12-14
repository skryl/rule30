import Rule30.CompassTrimOpposite

/-!
The number of source passes needed to decide the mark event is
logarithmic in the initial number of ones. If both active colors
produce at least one child, thirteen passes suffice.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
variable {T : Table} {x : State} {n : Nat}

theorem productive (a : T.rule 0≠[]) (b : T.rule 1≠[]) (h : First T x n) : n≤12 := by
  have u : Active 0 1 := by unfold Active;decide
  have w := flip u
  by_cases i : T.move 0=0
  · by_cases j : T.move 1=0
    · have := fixed u i j h
      omega
    have := moving w j i b h
    omega
  by_cases j : T.move 1=0
  · have := moving u i j a h
    omega
  by_cases c : Mixed (T.rule 0)
  · exact mixture u c j b h
  by_cases d : Mixed (T.rule 1)
  · exact mixture w d i a h
  have l : Lively T := by
    intro k hk
    rcases choose _ _ _ u hk with rfl|rfl
    · exact ⟨i,a⟩
    exact ⟨j,b⟩
  obtain ⟨m,r,g⟩ := plain c
  obtain ⟨k,s,f⟩ := plain d
  by_cases lo : n<7
  · omega
  obtain ⟨m1,m2⟩ := little l g f h (by omega)
  have sng : Single T := by
    intro j hj
    have r := List.length_pos_iff.mpr a
    have s := List.length_pos_iff.mpr b
    rcases choose _ _ _ u hj with rfl|rfl <;> omega
  by_cases eq : T.move 0=T.move 1
  · have same : Uniform T (T.move 0) := by
      intro j hj
      rcases choose _ _ _ u hj with rfl|rfl <;> simp [eq]
    have := constant sng same h
    omega
  exact opposite sng l eq h

def limit (n : Nat) := max 12 (2*n.log2+6)

theorem cutoff (h : First T x n) : n≤limit x.2.length := by
  have u : Active 0 1 := by unfold Active;decide
  unfold limit
  by_cases a : T.rule 0=[]
  · have := deleting u a h
    omega
  by_cases b : T.rule 1=[]
  · have := deleting (flip u) b h
    omega
  have := productive a b h
  omega

open Plan (Target)
open CTS (initial next)

def test (t : Target) (h : t.prog.size=3) (w : List Bool) :=
  let s := view t h (t.start w)
  ask (table t h) s (limit s.2.length)

theorem quick (t : Target) (h : t.prog.size=3) (w : List Bool) :
    test t h w=true ↔ Halts next t.marked (initial t.prog w) := by
  rw [←t.source_start,t.reach_iff,allPasses t h]
  constructor
  · intro y
    obtain ⟨m,_,f⟩ := when y
    exact ⟨m,f⟩
  rintro ⟨n,k⟩
  obtain ⟨m,f⟩ := earliest k
  exact yes f (cutoff f)

theorem allTables (t : Target) (h : t.prog.size=3) (w : List Bool) :
    Halts next t.marked (initial t.prog w) ↔
      ∃ n≤limit (view t h (t.start w)).2.length, t.reports (iterateSource t.advance (t.start w) n) := by
  constructor
  · intro g
    obtain ⟨n,e,f⟩ := when ((quick t h w).mpr g)
    exact ⟨n,e,(hits t h _ _).mpr f⟩
  rintro ⟨n,_,f⟩
  rw [←t.source_start,t.reach_iff]
  exact ⟨n,f⟩

end Rule30.Rotor.Front.Pair.Compass.Trim
