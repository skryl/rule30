import Rule30.PentaTollSwiftWakeStreamCount

/-!
An incoming high forces a high on every ray farther west within
half the distance rounded up. Compare a blank initial region. The
first high on each such ray must then come sooner in the comparison,
regardless of any unknown cells even farther west.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
set_option Elab.async false
set_option maxHeartbeats 1600000

def Blank (x : Row) (k : Nat) := ∀ i≤1-(↑k:Int),x i=false
def span (k n : Nat) := (n-k+1)/2

variable {x y : Row} {k n : Nat} {j : Int}

theorem markerOnly (k : Nat) : Blank (row []) k := by
  intro i l
  by_cases h : i≤0
  · exact finite [] i (.inl (by simp;omega))
  rw [show i=1 by omega]
  exact (mark []).1

theorem literal {w : List Bool} (l : w.length<k) : Blank (row w) k :=
  fun i h => finite w _ (.inl (by omega))

theorem quiet (a : Int) (e : ∀ i≤a,x i=false) (t : Nat) (i : Int)
    (v : i+2*↑t≤a) : Ruler.frame x t i=false := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];exact e _ (by omega)
  | succ t ih =>
    rw [step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem Blank.low (e : Blank x k) (l : k≤n) (u : Nat) (v : u≤span k n) :
    Ruler.frame x u (-↑n)=false :=
  quiet _ e _ _ (by unfold span at v;omega)

theorem forced (x : Row) (t : Nat) (l : k≤n)
    (a : Ruler.frame x t j=true) :
    ∃ u,u≤span k n ∧ Ruler.frame x (t+u) (j+↑k-↑n)=true := by
  by_cases e : k=n
  · refine ⟨0,by omega,?_⟩
    rw [e,Nat.add_zero,Int.add_sub_cancel];exact a
  apply Classical.byContradiction
  intro no
  have low (s : Nat) (b : t≤s) (c : s≤t+span k n) :
      Ruler.frame x s (j+↑k-↑n)=false := by
    cases h : Ruler.frame x s (j+↑k-↑n)
    · rfl
    exact False.elim (no ⟨s-t,by omega,by rwa [Nat.add_sub_of_le b]⟩)
  have b := zeros x (j+↑k-↑n) t (span k n)
    (fun u r g => (low (u+1) (by omega) (by omega)).trans (low u r (by omega)).symm)
    j (by omega) (by unfold span;omega)
  rw [a] at b
  contradiction

theorem sooner (e : Blank x k) (l : k≤n) (v : y (-↑k)=true) :
    ∃ u,u≤span k n ∧ Ruler.frame x u (-↑n)=false ∧ Ruler.frame y u (-↑n)=true := by
  obtain ⟨u,b,g⟩ := forced y 0 l (j:= -↑k) (by rw [Ruler.origin,v])
  rw [Nat.zero_add,show -(↑k:Int)+↑k-↑n= -↑n by omega] at g
  exact ⟨u,b,e.low l _ b,g⟩

theorem natural (e : Blank x k) (l : k≤n) {p : Nat}
    (f : Ruler.frame x p (-↑k)≠x (-↑k)) :
    ∃ u,u≤span k n ∧ Ruler.frame x u (-↑n)=false ∧ Ruler.frame x (p+u) (-↑n)=true := by
  have a : Ruler.frame x p (-↑k)=true := by
    rw [e _ (by omega)] at f
    exact (show ∀ b : Bool,b≠false → b=true by decide) _ f
  obtain ⟨u,b,g,d⟩ := sooner e l a
  exact ⟨u,b,g,by rw [Ruler.add];exact d⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
