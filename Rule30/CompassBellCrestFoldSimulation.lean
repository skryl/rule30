import Rule30.CompassBellCrestFoldClock

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile.Difference (detector)

variable {xs ys : Data} {i j : Nat} {x : Row} {s r : CTS.Config target.prog}

theorem history (h : run (board xs) i=run (board ys) j) : xs=ys ∧ i=j := by
  obtain ⟨w,t⟩ := HistoryTag.unique h
  have z := congrArg parse w
  rw [parsed,parsed] at z
  exact ⟨z,t⟩

theorem identified (h : scene xs i=scene ys j) : xs=ys ∧ i=j := by
  obtain ⟨rfl,t⟩ := history h
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := strict l;omega
  · exact l
  have := strict l;omega

def sim : Simulation (@CTS.next target.prog) target.marked detector where
  Rel s x := ∃ (xs : Data) (j : Nat),Ready xs j ∧ s=atStep xs j ∧ x=scene xs j
  finish := by
    rintro _ _ ⟨xs,j,h,rfl,rfl⟩ m
    rcases (report h).mpr m with g|g
    · exact ⟨0,g⟩
    exact ⟨1376,g⟩
  advance := by
    rintro _ _ ⟨xs,j,h,rfl,rfl⟩ m
    have d := (bounded j).1
    refine ⟨tick (j+1)-tick j,by omega,⟨xs,j+1,next h m,?_,?_⟩,?_⟩
    · exact (Fold.advance _ _).symm
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact noEarlier (next h m) (by omega)

theorem init (xs : Data) : sim.Rel (initial (seed xs)) (board xs) :=
  ⟨xs,0,fun _ l => by omega,rfl,rfl⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨xs,i,p,rfl,rfl⟩
  rcases g with ⟨ys,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identified e
  rfl

theorem active (e : Ready xs j) : (atStep xs j).tape≠[] := by
  intro h
  have stay {t : Nat} (l : j≤t) : (atStep xs t).tape=[] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction k with
    | zero => exact h
    | succ k ih =>
      unfold atStep at *
      rw [←Nat.add_assoc,advance,CTS.next,ih];exact ih
  by_cases q : Equal xs
  · obtain ⟨t,l,ys,v,g,f,_⟩ := q.grows j
    have z := stay l
    rw [atStep,g.1] at z
    have w := congrArg List.length (show paper ys v=[] from z)
    rw [paperSize,span,List.length_nil] at w;omega
  obtain ⟨k,b,g⟩ := complete (room xs) q 1
  have l : j≤4*k+1 := Nat.le_of_not_gt (fun v => e _ v g.first.2)
  have z := g.first.2.2
  have d := stay l
  rw [atStep] at d
  rw [d] at z;contradiction

theorem localReport (h : sim.Rel s x) : signal x ↔ target.marked s := by
  rcases h with ⟨xs,j,p,rfl,rfl⟩
  exact report p

theorem head (h : sim.Rel s x) (q : s.phase=target.mark) :
    s.tape.head?=some true ↔ signal x := by
  rw [localReport h]
  exact ⟨fun e => ⟨q,e⟩,fun e => e.2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
