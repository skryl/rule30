import Rule30.ForwardLoomRace

/-!
Both fronts set the same bit at site zero. Their first three values
there are 110 from the east and 111 from the west. The genuine arrival
is distinguished by a single fixed time word, even on an infinite orbit.
-/
namespace Rule30.ForwardLoom.Shutter
open Quick.Seven.Library.Steer (Present body width wall base)

/-- The last sample is at t. Test 77 zeros followed by 110. -/
def temporal (x : Row) (t : Nat) : Prop :=
  ∃ s, t=s+79 ∧ (∀ i<77, run x (s+i) 0=false) ∧
    run x (s+77) 0=true ∧ run x (s+78) 0=true ∧ run x (s+79) 0=false

def post (k : Nat) := if k≤31 then (body true).testBit (31-k) else base (31-↑k)

variable {x : Row} {n m u v : Nat}

theorem visits (h : Present x (-31) true) (k : Nat) : run x (11*k) 0=post k := by
  have g : Present (run x (11*k)) (-31+↑k) true := by
    simpa [Quick.Seven.Library.Steer.dur,Quick.Seven.Library.Steer.move] using h.repeat k
  rw [post]
  split
  · have e := g.window (31-k) (by dsimp [width];omega)
    rw [show -31+↑k+↑(31-k:Nat)=0 by omega] at e
    exact e.symm
  rw [g.below _ (by omega),wall,show 0-(-31+↑k)=31-↑k by omega]

private theorem active (k : Nat) : ¬ ∀ i : Fin 7, post (k+i.val)=false := by
  by_cases lo : k<32
  · have check : ∀ j : Fin 32, ¬ ∀ i : Fin 7, post (j.val+i.val)=false := by
      decide +kernel
    exact check ⟨k,lo⟩
  have check : ∀ j : Fin 137, ¬ ∀ i : Fin 7, base (↑j.val-↑i.val)=false := by
    decide +kernel
  intro g
  apply check ⟨((31-↑k:Int)%137).toNat,by omega⟩
  intro i
  have z := g i
  rw [post,if_neg (by omega)] at z
  rw [←z]
  unfold base
  dsimp only
  congr 2
  omega

theorem restored (h : Present x (-31) true) (s : Nat) :
    ¬ ∀ i<77, run x (s+i) 0=false := by
  intro g
  let k := (s+10)/11
  apply active k
  intro i
  rw [←visits h]
  have e := g (11*(k+i.val)-s) (by dsimp [k];omega)
  rw [show s+(11*(k+i.val)-s)=11*(k+i.val) by dsimp [k];omega] at e
  exact e

private theorem direction (x : Row) (a : x 0=true) (b : x (-1)=false) :
    run x 1 0=true ∧ run x 2 0=x (-2) := by
  have first : run x 1 0=true := by
    change localRule (x (-1)) (x 0) (x 1)=true
    simp [localRule,a,b]
  refine ⟨first,?_⟩
  change localRule (run x 1 (-1)) (run x 1 0) (run x 1 1)=_
  rw [first]
  change localRule (localRule (x (-2)) (x (-1)) (x 0)) true _=_
  simp [localRule,a,b]

theorem Waiting.zero (h : Waiting x u v) (s : Nat) (a : s<u) (b : s<v) :
    run x s 0=false :=
  ((h.advance s (by omega) (by omega) (by omega)).fronts (by omega)).2.1 0
    (by omega) (by omega)

theorem Waiting.reject (h : Waiting x u v) (a : u<v) :
    run x u 0=true ∧ run x (u+1) 0=true ∧ run x (u+2) 0=true ∧
    ∀ s, ¬temporal x s := by
  have q := h.advance u (by omega) (by omega) (by omega)
  rw [Nat.sub_self] at q
  have g := q.close (by omega)
  have b : run x u 0=true := (g.window 31 (by decide)).symm
  have d := direction _ b (g.window 30 (by decide)).symm
  have f : run x (u+2) 0=true := by
    rw [run_add,d.2]
    exact (g.window 29 (by decide)).symm
  refine ⟨b,by rw [run_add];exact d.1,f,?_⟩
  rintro _ ⟨s,_,z,c,_,e⟩
  by_cases early : s+77<u
  · rw [h.zero _ early (by omega)] at c
    contradiction
  by_cases atU : s+77=u
  · rw [show s+79=u+2 by omega,f] at e
    exact Bool.noConfusion e
  by_cases crossing : s≤u
  · have y := z (u-s) (by omega)
    rw [show s+(u-s)=u by omega,b] at y
    exact Bool.noConfusion y
  apply restored g (s-u)
  intro i hi
  rw [←run_add,show u+(s-u+i)=s+i by omega,z i hi]

theorem Waiting.accept (h : Waiting x u v) (a : v+64<u) (b : 77≤v) :
    temporal x (v+2) ∧ ∀ t<v+2, ¬temporal x t := by
  have q := h.advance v (by omega) (by omega) (by omega)
  rw [Nat.sub_self] at q
  have g := (q.fronts (by omega)).2.1
  have c : run x v 0=true := q.bit
  have d := direction _ c (g _ (by omega) (by omega))
  constructor
  · refine ⟨v-77,by omega,?_,?_,?_,?_⟩
    · intro i hi
      exact h.zero _ (by omega) (by omega)
    · rwa [show v-77+77=v by omega]
    · rw [show v-77+78=v+1 by omega,run_add,d.1]
    rw [show v-77+79=v+2 by omega,run_add,d.2,g _ (by omega) (by omega)]
  rintro t ht ⟨s,e,_,f,_,_⟩
  rw [h.zero _ (by omega) (by omega)] at f
  contradiction

theorem Counters.trace (h : Counters x n m) :
    (∃ t, temporal x t) ↔ n<m := by
  unfold Counters closeAt arrive at h
  constructor
  · rintro ⟨t,y⟩
    exact Nat.gt_of_not_le (fun b => (h.reject (by omega)).2.2.2 t y)
  intro a
  exact ⟨_,(h.accept (by omega) (by omega)).1⟩

end Rule30.ForwardLoom.Shutter
