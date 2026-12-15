import Rule30.ForwardLoomChorusTable

/-! A silent test determines the physical triple from its fifth
sample onwards. In particular it forces both sites 1 and 2 onto
an eleven-cycle, even if the initial phase was unknown. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)

def triple (x : Row) (t : Nat) : Triple := ⟨word (run x t) 0 3, short ..⟩

variable {x : Row} {s t : Nat} {p : Phase}

theorem cells (x : Row) (t : Nat) :
    (triple x t).val.testBit 0=run x t 0 ∧
    (triple x t).val.testBit 1=run x t 1 ∧
    (triple x t).val.testBit 2=run x t 2 := by
  dsimp only [triple]
  rw [word_bit _ _ (show 0<3 by decide),word_bit _ _ (show 1<3 by decide),
    word_bit _ _ (show 2<3 by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem read (x : Row) (t : Nat) : output (triple x t)=sample x t := by
  have h := cells x t
  rw [output,h.1,h.2.2]
  rfl

theorem lawful (x : Row) (t : Nat) : edge (triple x t) (triple x (t+1))=true := by
  have h := cells x t
  have v := cells x (t+1)
  rw [edge,h.1,h.2.1,h.2.2,v.2.1,v.2.2]
  simp only [run,step,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,
    show (2:Int)-1=1 by decide,beq_self_eq_true,Bool.true_and]
  cases e : run x t 2 <;> simp [localRule]

def locked (x : Row) (s : Nat) (p : Phase) :=
  ∀ j, sample x (s+j)=pulse (advance p j)

theorem history (h : locked x s p) (d : Nat) (g : d≤4) (u : Nat) (a : d≤u) :
    inside (past d) (advance p u) (triple x (s+u)) := by
  induction d generalizing u with
  | zero => exact seed _ _ ((read ..).trans (h u))
  | succ d ih =>
    cases u with
    | zero => omega
    | succ u =>
      have e := forward ⟨d,by omega⟩ _ _ _ (ih (by omega) u (by omega)) (lawful x (s+u))
      rw [advance_add, Nat.add_assoc] at e
      exact e ((read ..).trans (h (u+1)))

theorem forecast (h : locked x s p) (d : Nat) (g : d≤2) (u : Nat) :
    inside (future d) (advance p u) (triple x (s+u)) := by
  induction d generalizing u with
  | zero => exact seed _ _ ((read ..).trans (h u))
  | succ d ih =>
    have e := ih (by omega) (u+1)
    rw [←advance_add,←Nat.add_assoc] at e
    exact reverse ⟨d,by omega⟩ _ _ _ e (lawful x (s+u)) ((read ..).trans (h u))

theorem force (h : locked x s p) (j : Nat) (l : 4≤j) :
    triple x (s+j)=triple x (s+j+11) := by
  have a := history h 4 (by decide) (j+11) (by omega)
  have b := forecast h 2 (by decide) (j+11)
  have z : advance p (j+11)=advance p j := by
    apply Fin.ext
    dsimp only [advance]
    omega
  rw [z, ←Nat.add_assoc] at a b
  exact fixed _ _ _ (history h _ (by decide) j l) (forecast h _ (by decide) j) a b

theorem pair (h : locked x s p) (j : Nat) (l : 4≤j) :
    Echo.reading x 1 (s+j)=Echo.reading x 1 (s+j+11) := by
  have u := (cells x (s+j)).2
  rw [force h j l] at u
  have v := (cells x (s+j+11)).2
  exact Prod.ext (u.1.symm.trans v.1) (u.2.symm.trans v.2)

theorem hear {n : Nat} (h : Armed x (site n)) (r : rings x) (s : Nat) :
    listening x s := by
  apply Classical.byContradiction
  intro z
  obtain ⟨p,g⟩ := quiet z
  obtain ⟨k,e⟩ := (Echo.restart h (by unfold site;omega : (1:Int)+1<site n) (s+4)).mpr r
  rw [Nat.add_assoc s 4 k] at e
  exact e (pair g (4+k) (by omega))

end Rule30.ForwardLoom.Chorus
