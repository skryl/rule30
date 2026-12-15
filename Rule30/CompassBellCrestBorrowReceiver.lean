import Rule30.CompassBellCrestBorrowClock

/-!
At the final candidate command a single cell holds the literal
head. Forcing this cell to either value forces the stationary
pattern to match or fail on the very next tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Register (detector)
open Buffer (margin duration endTime zeros)

variable {a : Input} {i j : Nat}

theorem arrivedFinal (a : Input) :
    (∀ i : Int, i< -1 → scene a a.checkAt i=zeros i) ∧
    scene a a.checkAt (-1)=decide a.hit := by
  have p := (installed a).complete.received (by unfold margin;omega)
  rw [←run_add,decision,spanAll] at p
  simp only [scene,tickAt,time,Buffer.read,Nat.add_sub_cancel,length]
  exact p

theorem literal (a : Input) :
    (a.atStep a.checkAt).tape.head?=some (scene a a.checkAt (-1)) := by
  rw [a.candidate.2,(arrivedFinal a).2]

theorem controls (a : Input) (b : Bool) :
    detector.fires (step (Input.force (scene a a.checkAt) b)) ↔ b=true := by
  have g : ∀ i : Int, i< -1 → Input.force (scene a a.checkAt) b i=zeros i := by
    intro i hi
    rw [Input.force,if_neg (by omega)]
    exact (arrivedFinal a).1 i hi
  have q := Register.verdict (b:=false) (c:=false) (d:=false) b g (by rw [Input.force,if_pos rfl])
  simpa using q

theorem passes (l : i<a.h) :
    a.Ready (visit a i) ∧ (a.atStep (visit a i)).phase≠target.mark := by
  have p := Input.visits a _ (Nat.le_of_lt (prefinal l))
  refine ⟨p,?_⟩
  intro h
  have z : (visit a i)%36=15 := (a.phaseAt p).symm.trans (congrArg Fin.val h)
  rw [aligns l] at z
  omega

theorem common {a b : Input} (h : a.h=b.h) (j : Nat) : tick a j=tick b j := by
  unfold tick Input.checkAt
  rw [h]

theorem atDate (a : Input) (j : Nat) : tick a j+1=time a.h ↔ j=a.checkAt := by
  have v := (size a).1
  have g := tickAt a
  constructor
  · intro d
    rcases Nat.lt_trichotomy j a.checkAt with l|l|l
    · have := strict a l;omega
    · exact l
    have := strict a l;omega
  rintro rfl;omega

theorem report (e : a.Ready j) :
    detector.fires (step (scene a j)) ↔ target.marked (a.atStep j) := by
  rw [scene,←run,exact,Input.test e]
  exact and_congr (atDate _ _) Iff.rfl

theorem prior (e : a.Ready j) {t : Nat} (l : t<tick a j) :
    ¬detector.fires (run (board a) t) := by
  intro u
  obtain ⟨rfl,p⟩ := (exact a t).mp u
  have q := Input.early e p
  have g := tickAt a
  rcases Nat.lt_or_eq_of_le q with b|rfl
  · have := strict a b;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
