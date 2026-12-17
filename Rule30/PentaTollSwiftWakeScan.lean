import Rule30.PentaTollSwiftWakeProbeDeep

/-!
A single raw high alarm, alternating between two neighboring sites.
It stays dark for 2m+2 ticks if and only if all 4m+3 cells in the
initial interval were zero. There is no mark, state or boundary
assumption in this equivalence. A high anywhere in the interval is
guaranteed to produce a report during the test.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 2200000

def Block (x : Row) (j : Int) (h : Nat) :=
  ∀ i,j-↑h≤i → i≤j+↑h+2 → x i=false
def Silent (x : Row) (j : Int) (m : Nat) :=
  ∀ u,u<2*m+2 → run x u (j+↑(u%2:Nat))=false

variable {x : Row} {j : Int} {h m : Nat}

theorem expand (a : Block x j h) (b : Block (run x 2) j h) :
    Block x j (h+2) := by
  let e := j+↑h+2
  let w := j-↑h
  have f := b e (by unfold e;omega) (by unfold e;omega)
  rw [two,a _ (by unfold e;omega) (by unfold e;omega),
    a _ (by unfold e;omega) (by unfold e;omega),a _ (by unfold e;omega) (by unfold e;omega)] at f
  have east : x (e+1)=false ∧ x (e+2)=false := by
    simp at f
    exact f
  have back (i : Int) (l : w≤i) (u : i≤w+1) : x (i-2)=false := by
    have right (p : Int) (lo : i<p) (hi : p≤i+2) : x p=false := by
      by_cases g : p=e+1
      · rw [g];exact east.1
      exact a _ (by unfold w at l;omega) (by unfold w at u;unfold e at g;omega)
    have c := b i (by exact l) (by unfold w at u;omega)
    rw [two,right (i+1) (by omega) (by omega),right (i+2) (by omega) (by omega)] at c
    simpa using c
  intro i l r
  by_cases z : i=e+2
  · rw [z];exact east.2
  by_cases u : i=e+1
  · rw [u];exact east.1
  by_cases v : i<w
  · have g := back (i+2) (by unfold w;omega) (by omega)
    rwa [Int.add_sub_cancel] at g
  exact a _ (by unfold w at v;omega) (by unfold e at z u;omega)

theorem Silent.zero (q : Silent x j 0) : Block x j 0 := by
  have a : x j=false := by simpa [run] using q 0 (by decide)
  have b : run x 1 (j+1)=false := q 1 (by decide)
  rw [sent,a] at b
  have g : x (j+1)=false ∧ x (j+2)=false := by simpa using b
  intro i l u
  have z : i=j ∨ i=j+1 ∨ i=j+2 := by omega
  rcases z with rfl|rfl|rfl
  · exact a
  · exact g.1
  exact g.2

theorem Silent.block (q : Silent x j m) : Block x j (2*m) := by
  induction m generalizing x with
  | zero => exact q.zero
  | succ m ih =>
    rw [Nat.mul_succ]
    refine expand (ih (x:=x) (fun u l => q u (by omega))) (ih (x:=run x 2) ?_)
    intro u l
    rw [←run_add,show u%2=(2+u)%2 by omega]
    exact q _ (by omega)

theorem Block.silent (q : Block x j (2*m)) : Silent x j m := by
  have dark (t : Nat) (i : Int) (l : j-↑(2*m:Nat)≤i-↑t)
      (u : i+↑t≤j+↑(2*m:Nat)+2) : run x t i=false := by
    induction t generalizing i with
    | zero => exact q _ (by omega) (by omega)
    | succ t ih =>
      rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]
      rfl
  exact fun _ l => dark _ _ (by omega) (by omega)

theorem capture (x : Row) (j : Int) (m : Nat) :
    Silent x j m ↔ Block x j (2*m) := ⟨Silent.block,Block.silent⟩

theorem report (v : ¬Block x j (2*m)) :
    ∃ u,u<2*m+2 ∧ run x u (j+↑(u%2:Nat))=true := by
  apply Classical.byContradiction
  intro no
  apply v
  apply Silent.block
  intro u l
  cases g : run x u (j+↑(u%2:Nat))
  · rfl
  exact False.elim (no ⟨u,l,g⟩)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
