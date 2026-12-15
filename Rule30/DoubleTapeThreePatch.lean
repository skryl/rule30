import Rule30.DoubleTapeThreeBranch

/-!
Only 404 cells per turn and a common 42-cell header are needed to
run a finite program. The rest of both half-lines can be arbitrary.
The primitive update reads two physical state sites and two key sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler
set_option Elab.async false

def control (x : Row) : Key := if x (-28) then gate (x (-3)) else 0

variable {x y : Row} {s : Script} {n i : Nat} {q : State} {k : Key}

theorem Drive.control (d : Drive x k) : control x=k := by
  rw [Three.control,d _ (by decide) (by decide),d _ (by decide) (by decide)]
  exact (show ∀ a : Key, (if card a (-28) then gate (card a (-3)) else 0)=a by decide) k

theorem Live.physical (h : Live x s i q) :
    control x=s i ∧ Three.read x=q ∧ Three.read (run x 404)=Three.next (control x) (Three.read x) := by
  rw [h.lower.drive.control,h.read,h.next.read]
  exact ⟨rfl,rfl,rfl⟩

theorem Mode.window (h : Mode x q)
    (e : ∀ j : Int, -2≤j → j<40 → y j=x j) : Mode y q := by
  constructor
  · intro i hi
    unfold width at hi
    exact (e _ (by omega) (by omega)).trans (h.now i hi)
  intro i hi
  refine Eq.trans (light_cone ?_) (h.later i hi)
  unfold age
  unfold span at hi
  exact fun _ _ _ => e _ (by omega) (by omega)

def Patch (x : Row) (s : Script) (q : State) (n : Nat) : Prop :=
  (∀ j : Int, -2-↑(404*n:Nat)≤j → j< -2 → x j=build s 0 n (j+2)) ∧
  (∀ j : Int, -2≤j → j<40 → x j=select (seed 2) q j)

theorem Patch.complete (h : Patch x s q n) :
    ∃ y, Live y s 0 q ∧ ∀ j : Int, -2-↑(404*n:Nat)≤j → x j=y j := by
  let y : Row := fun j => if j< -2 then tape s 0 (j+2) else x j
  refine ⟨y,⟨?_,((seed_ready 2).select q).window ?_⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=tape s 0 (j+ -2+2) from if_pos (by omega),
      show j+ -2+2=j by omega]
  · intro j lo hi
    exact (if_neg (by omega) : y j=x j).trans (h.2 j lo hi)
  intro j lo
  unfold y
  split
  · exact (h.1 j lo (by omega)).trans (tape.prefix s 0 n (j+2) (by omega) (by omega)).symm
  rfl

theorem Patch.correct (h : Patch x s q n) (le : i≤n) :
    Mode (run x (404*i)) (state s q i) ∧ (i<n → Drive (run x (404*i)) (s i)) := by
  obtain ⟨y,a,e⟩ := h.complete
  have z := a.advance i
  have eq (j : Int) (lo : -2-↑(404*n:Nat)+↑(404*i:Nat)≤j) :
      run x (404*i) j=run y (404*i) j := by
    have v := Ruler.same e (404*i) (j-↑(404*i:Nat)) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at v
  refine ⟨z.2.copy (fun _ _ => eq _ (by omega)),?_⟩
  intro lt j lo hi
  exact (eq j (by omega)).trans (z.lower.drive j lo hi)

theorem Patch.physical (h : Patch x s q n) (lt : i<n) :
    let y := run x (404*i)
    control y=s i ∧ read y=state s q i ∧
    read (run x (404*(i+1)))=next (control y) (read y) := by
  obtain ⟨a,b⟩ := h.correct (Nat.le_of_lt lt)
  dsimp only
  rw [(b lt).control,a.readout,(h.correct (Nat.succ_le_of_lt lt)).1.readout,state]
  exact ⟨rfl,rfl,rfl⟩

theorem Patch.tables {p : Program} (h : Patch x (compile p) q (5*n)) (le : i≤n) :
    read (run x (2020*i))=eval p q i := by
  rw [show 2020*i=404*(5*i) by omega,(h.correct (i:=5*i) (by omega)).1.readout,compile.correct]

theorem Patch.branches {a : Code} {p : Bits} (h : Patch x (program a p) q (11*n)) (le : i≤n) :
    read (run x (4444*i))=execute a p q i := by
  rw [show 4444*i=404*(11*i) by omega,(h.correct (i:=11*i) (by omega)).1.readout,program.correct]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
