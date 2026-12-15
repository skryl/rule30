import Rule30.CompassBellCrestSwapClock

/-!
One map from source tapes to rows. All source transitions have
strictly positive durations, independent of both tallies. A related
row determines the input, step number and literal binary configuration.
The mark is a fixed finite test at every related row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile.Register (detector)

variable {a b : Input} {i j : Nat} {x : Row} {s r : CTS.Config target.prog}

theorem history (h : run (board a) i=run (board b) j) : a=b ∧ i=j := by
  obtain ⟨w,t⟩ := HistoryTag.unique h
  have g := congrArg Split.height w
  have l := congrArg Grid.leftCount w
  have p := congrArg Grid.rightCount w
  rw [Grid.heightCorrect,Grid.heightCorrect] at g
  rw [Grid.leftCorrect,Grid.leftCorrect] at l
  rw [Grid.rightCorrect,Grid.rightCorrect] at p
  cases a;cases b
  simp only at g l p
  exact ⟨by rw [Grid.Input.mk.injEq];exact ⟨g,l,p⟩,t⟩

theorem identified (h : scene a i=scene b j) : a=b ∧ i=j := by
  obtain ⟨rfl,t⟩ := history h
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := strict a l;omega
  · exact l
  have := strict a l;omega

def sim : Simulation (@CTS.next target.prog) target.marked detector where
  Rel s x := ∃ (a : Input) (j : Nat),a.Ready j ∧ s=a.atStep j ∧ x=scene a j
  finish := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    exact ⟨1,(report h).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    have d : tick a j < tick a (j+1) := strict a (Nat.lt_succ_self j)
    refine ⟨tick a (j+1)-tick a j,by omega,⟨a,j+1,h.next m,?_,?_⟩,?_⟩
    · exact (Grid.advance _ _).symm
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact prior (h.next m) (by omega)

theorem init (a : Input) : sim.Rel (initial a.seed) (board a) :=
  ⟨a,0,fun _ l => by omega,rfl,by rw [scene,beginNow];rfl⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identified e
  rfl

theorem nextSignal (h : sim.Rel s x) : detector.fires (step x) ↔ target.marked s := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  exact report p

def bit (y : Row) : Bool :=
  (List.finRange detector.pattern.length).all fun j =>
    step y (detector.start + j.val) == detector.pattern.get j

theorem bitOn (x : Row) : bit x=true ↔ detector.fires (step x) := by
  have l {n : Nat} (j : Fin n) : j ∈ List.finRange n := by
    refine List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_finRange];exact j.isLt,?_⟩
    rw [List.getElem_finRange];rfl
  simp only [bit,List.all_eq_true,l,forall_const,beq_iff_eq,Detector.fires]

theorem head (h : sim.Rel s x) (q : s.phase=target.mark) :
    s.tape.head?=some (bit x) := by
  have b := (bitOn x).trans (nextSignal h)
  rcases h with ⟨a,i,p,rfl,rfl⟩
  have z := a.active p
  change _ ↔ _ ∧ _ at b
  generalize (a.atStep i).tape=w at *
  rcases w with _|⟨(_|_),_⟩ <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
