import Rule30.CompassBellCrestGridPaceSimulation

/-!
No finite-state scan can label the valid binary tapes correctly,
even if any specified finite number of initial heights is omitted.
Count three transformations, including the inert final suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace
open Pulse (Word)
open Ring.Peak

theorem nonregular (d : Nat) {L : Word → Prop}
    (labels : ∀ a : Job,d≤a.input.h → (L a.seed ↔ accepts a.seed)) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  obtain ⟨f⟩ := tableCount count init
  let c := f.pair (f.pair f)
  let h := c.size+d+1
  let move (w : Word) (s : S) := w.foldl step s
  let effects (m : Nat) := (move (copies U m),
    move (copies N (2^h-m)++copies W m),move (copies X (pad h m)))
  have distinguish (m n : Nat) (x : m<c.size+1) (y : n<c.size+1) (l : m<n)
      (e : effects m=effects n) : False := by
    have b : h<2^h := Nat.lt_two_pow_self
    have lm : c.size<h := by unfold h;omega
    have ld : d≤h := by unfold h;omega
    let a : Job := ⟨⟨h,m,n,by omega,by omega⟩,by change 0<h;omega⟩
    let w : Job := ⟨⟨h,n,n,by omega,by omega⟩,by change 0<h;omega⟩
    have read (u : Job) (b : d≤u.input.h) :
        flag (u.seed.foldl step init)=true ↔ u.hit := ((ok _).trans (labels u b)).trans u.verdict
    have agree : a.seed.foldl step init=w.seed.foldl step init := by
      have u : move (copies U m)=move (copies U n) := congrArg Prod.fst e
      have v : move (copies N (2^h-m)++copies W m)=move (copies N (2^h-n)++copies W n) :=
        congrArg (fun z => z.2.1) e
      have z : move (copies X (pad h m))=move (copies X (pad h n)) :=
        congrArg (fun z => z.2.2) e
      unfold move at u v z
      simp only [Job.seed,Input.seed,tape,unroll,a,w,List.foldl_append]
      simp only [List.foldl_append] at v
      rw [congrFun u,congrFun v,congrFun z]
    have g := (read a ld).mpr l
    rw [agree] at g
    exact Nat.lt_irrefl _ ((read w ld).mp g)
  suffices c.size+1≤c.size by omega
  apply Triad.numbers (fun i => c.index (effects i)) _ _ (fun _ _ => c.below _)
  intro i j x y e
  have r := c.distinct _ _ e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (distinguish _ _ x y l r)
  · exact l
  exact False.elim (distinguish _ _ y x l r.symm)

theorem sourceNonregular : ¬Color.regular accepts := nonregular 0 (fun _ _ => Iff.rfl)

open Queue.Tower.Sentry.Canal.Compare.Pace (everyTick)

theorem physicalNonregular :
    ¬Color.regular (fun w => Watched.alarm.eventually (Queue.Tower.Sentry.Canal.Compare.Pace.code.row w)) :=
  nonregular 0 (fun a _ => everyTick a)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace
