import Rule30.CompassBellCrestLoomClock

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open HiddenTile.Difference (detector)

variable {w v : Word} {i j : Nat} {x : Row} {s r : CTS.Config target.prog}

theorem identified (h : scene w i=scene v j) : w=v ∧ i=j := by
  obtain ⟨rfl,t⟩ := HistoryTag.unique h
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := strict l;omega
  · exact l
  have := strict l;omega

def sim : Simulation (@CTS.next target.prog) target.marked detector where
  Rel s x := ∃ (w : Word) (j : Nat),Valid w ∧ Before w j ∧ s=state w j ∧ x=scene w j
  finish := by
    rintro _ _ ⟨w,j,e,h,rfl,rfl⟩ m
    rcases (report e h).mpr m with g|g
    · exact ⟨0,g⟩
    exact ⟨1376,g⟩
  advance := by
    rintro _ _ ⟨w,j,e,h,rfl,rfl⟩ m
    have d := (bounded j).1
    refine ⟨tick (j+1)-tick j,by omega,⟨w,j+1,e,next h m,?_,?_⟩,?_⟩
    · exact (Fold.advance _ _).symm
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact noEarlier e (next h m) (by omega)

theorem init (e : Valid w) : sim.Rel (initial w) (board w) :=
  ⟨w,0,e,fun _ l => by omega,rfl,rfl⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨w,i,_,_,rfl,rfl⟩
  rcases g with ⟨v,j,_,_,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identified e
  rfl

theorem active (e : Valid w) (p : Before w j) : (state w j).tape≠[] := by
  intro h
  have stay {t : Nat} (l : j≤t) : (state w t).tape=[] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction k with
    | zero => exact h
    | succ k ih => rw [←Nat.add_assoc,Fold.advance,CTS.next,ih];exact ih
  rcases e.outcome with ⟨g,_⟩|⟨k,_,f,_⟩
  · obtain ⟨t,l,v,z,q⟩ := g j
    have d := stay l
    rw [z.1] at d
    have a := congrArg List.length (show v=[] from d)
    rw [List.length_nil] at a;omega
  have l : j≤8*k+5 := Nat.le_of_not_gt (fun v => p _ v f.2)
  have z := f.2.2
  rw [stay l] at z
  contradiction

theorem localReport (h : sim.Rel s x) : signal x ↔ target.marked s := by
  rcases h with ⟨w,j,e,p,rfl,rfl⟩
  exact report e p

theorem head (h : sim.Rel s x) (q : s.phase=target.mark) :
    s.tape.head?=some true ↔ signal x := by
  rw [localReport h]
  exact ⟨fun e => ⟨q,e⟩,fun e => e.2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
