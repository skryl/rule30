import Rule30.TransitSingleSeed

/-!
The same single-copy seed works, conditionally, on any sufficiently
large ring. The sampled register starts at site zero and moves at the
maximum eastward speed. Its past cones never extend west of zero.
-/
namespace Rule30.Transit.SingleCopy
open Selector (Address Table)
variable {k N : Nat}

def ring (x : X) (N : Nat) (z : Address k) (i : Int) :=
  line x z (i % (N : Int))

theorem period (x : X) (z : Address k) (i : Int) :
    ring x N z (i+↑N) = ring x N z i := by
  simp [ring,Int.add_emod]

theorem agree (x : X) (z : Address k) (i : Int) (lo : 0≤i) (hi : i<(N:Int)) :
    ring x N z i = line x z i := by
  rw [ring,Int.emod_eq_of_lt lo hi]

theorem transfer {x : X} {f : Table k} {t : Nat} (e : Shows x f t)
    (large : k+2+2*t<N) (z : Address k) (i : Nat) (inside : i<k+3) :
    run (ring x N z) t (↑t+(i:Int)) =
      if i=0 then f z else ring x N z i := by
  rw [agree x z i (by omega) (by omega),←e z i inside]
  exact light_cone fun j l r => agree x z j (by omega) (by omega)

/-- In one period or on the line all sites outside the ordered
input interval carry constants, and the j-th input occurs at j+2. -/
def Once (board : Address k → Row) (N : Nat) :=
  (∀ z (j : Fin k), board z (↑j.val+2) = z j) ∧
  ∀ i : Int, 0≤i → (N=0 ∨ i<↑N) → (i<2 ∨ ↑k+1<i) →
    ∀ z w, board z i = board w i

theorem lineOnce (x : X) : Once (k:=k) (line x) 0 := by
  constructor
  · intro z j
    rw [layout,dif_pos (by omega)]
    exact congrArg z (Fin.ext (by dsimp;omega))
  · intro i _ _ e z w
    rw [layout,layout,dif_neg (by omega),dif_neg (by omega)]

theorem ringOnce (x : X) (large : k+2<N) : Once (k:=k) (ring x N) N := by
  constructor
  · intro z j
    rw [agree x z _ (by omega) (by omega)]
    exact (lineOnce x).1 z j
  · intro i lo hi e z w
    rw [agree x z _ lo (by omega),agree x w _ lo (by omega)]
    exact (lineOnce x).2 i lo (Or.inl rfl) e z w

/-- One common sample per truth table on the line and every
sufficiently large ring. Only the exterior and the sample schedule
are existential. All variables occur once, in order. -/
theorem complete (h : Transitive) (k : Nat) :
    ∃ (x : X) (L : Nat), k+3≤L ∧
      Once (k:=k) (line x) 0 ∧
      (∀ (z : Address k) i, i<0 ∨ (L:Int)≤i → line x z i=false) ∧
      (∀N, L≤N → Once (k:=k) (ring x N) N) ∧
      ∀ f : Table k, ∃ t, Shows x f t ∧
        ∀ N, L≤N → ∀z : Address k, ∀i : Nat, i<k+3 →
          run (ring x N z) t (↑t+(i:Int)) =
            if i=0 then f z else ring x N z i := by
  obtain ⟨x,H,e⟩ := bounded (transitive_iff.mp h) k
  obtain ⟨n,a⟩ := finiteLine (k:=k) x
  refine ⟨x,k+3+n+2*H,by omega,lineOnce x,fun z i hi => a z i (by omega),
    fun _ large => ringOnce x (by omega),fun f => ?_⟩
  obtain ⟨t,b,d⟩ := e f
  exact ⟨t,d,fun _ large => transfer d (by omega)⟩

end Rule30.Transit.SingleCopy
