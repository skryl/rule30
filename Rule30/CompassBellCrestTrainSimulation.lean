import Rule30.CompassBellCrestTrainLive

/-!
One map from source tapes to rows. All source transitions have
strictly positive durations, independent of both tallies. A related
row determines the input, step number and literal binary configuration.
The mark is a fixed finite test at every related row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile.Register (detector)

variable {a b : Input} {i j : Nat} {x : Row} {s r : CTS.Config target.prog}

theorem history (h : run (board a) i=run (board b) j) : a=b ∧ i=j := by
  obtain ⟨w,t⟩ := HistoryTag.unique h
  have g := congrArg Split.height w
  have l := congrArg Grid.leftCount w
  have p := congrArg Grid.rightCount w
  rw [(parse a).1,(parse b).1] at g
  rw [(parse a).2.1,(parse b).2.1] at l
  rw [(parse a).2.2,(parse b).2.2] at p
  cases a;cases b
  simp only at g l p
  exact ⟨by rw [Grid.Input.mk.injEq];exact ⟨g,l,p⟩,t⟩

theorem identified (h : scene a i=scene b j) : a=b ∧ i=j := by
  obtain ⟨rfl,t⟩ := history h
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := strict a.h l;omega
  · exact l
  have := strict a.h l;omega

def sim : Simulation (@CTS.next target.prog) target.marked detector where
  Rel s x := ∃ (a : Input) (j : Nat),Ready a j ∧ s=atStep a j ∧ x=scene a j
  finish := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    exact ⟨1,(report h).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    have d : tick a.h j < tick a.h (j+1) := strict a.h (Nat.lt_succ_self j)
    refine ⟨tick a.h (j+1)-tick a.h j,by omega,⟨a,j+1,next h m,?_,?_⟩,?_⟩
    · exact (Grid.advance _ _).symm
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact prior (next h m) (by omega)

theorem init (a : Input) : sim.Rel (initial (seed a)) (board a) :=
  ⟨a,0,fun _ l => by omega,rfl,by rw [scene,beginNow];rfl⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identified e
  rfl

theorem nextSignal (h : sim.Rel s x) : detector.fires (step x) ↔ target.marked s := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  exact report p

theorem head (h : sim.Rel s x) (q : s.phase=target.mark) :
    s.tape.head?=some (bit x) := by
  have b := (bitOn x).trans (nextSignal h)
  rcases h with ⟨a,i,p,rfl,rfl⟩
  have z := active p
  change _ ↔ _ ∧ _ at b
  generalize (atStep a i).tape=w at *
  rcases w with _|⟨(_|_),_⟩ <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
