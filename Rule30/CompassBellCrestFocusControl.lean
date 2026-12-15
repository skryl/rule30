import Rule30.CompassBellCrestFocusOnset

/-!
The complement of the single command-boundary cell at site four
causes the current report. This is a diagnostic intervention,
never an operation in the simulation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank)

variable {a : Bank} {j : Nat} {s : CTS.Config model.prog} {x : Row}

theorem fifth (p : sim.Rel s x) : x 5=true := by
  rcases p with ⟨a,j,e,rfl,rfl⟩
  by_cases m : model.marked (a.atStep j)
  · exact ((activeOnset e m) 4 (by decide)).symm
  have v : Blind.branch (scene a j) 0=false :=
    Bool.eq_false_iff.mpr (fun q => m ((boundary e).mp ((Bool.not_eq_true' _).mp q)))
  have w := (guardAt e).2.enter
  rw [v] at w
  obtain ⟨z,r,u⟩ := w
  have c : ∀ n∈Blind.route false 0,n.testBit 4=true := by decide +kernel
  exact (u 4 (by decide)).symm.trans (c _ r)

theorem commandPrefix (p : sim.Rel s x) :
    x 1=false ∧ x 2=false ∧ x 3=true ∧ x 5=true := by
  have u := fifth p
  rcases p with ⟨a,j,e,rfl,rfl⟩
  obtain ⟨w,g,q⟩ := (guardAt e).1.2
  have tab : ∀ v∈Blind.table 0,v.1.testBit 0=false ∧ v.1.testBit 1=false ∧ v.1.testBit 2=true :=
    by decide +kernel
  simp only [Blind.read,Blind.bits,Prod.mk.injEq] at q
  obtain ⟨b,c,d⟩ := tab _ g
  exact ⟨q.1.trans b,q.2.1.trans c,q.2.2.1.trans d,u⟩

theorem lowerTrial (p : sim.Rel s x) (v : Bool) : Lower (trial x 4 v) 0 0 := by
  rcases p with ⟨a,j,e,rfl,rfl⟩
  intro i
  rw [trial,if_neg (by omega)]
  exact (guardAt e).1.1 _

theorem forced (p : sim.Rel s x) : Watched.Control.First (trial x 4 false) 11 := by
  obtain ⟨z,u,r,q⟩ := commandPrefix p
  have h : Blind.Start (trial x 4 false) 0 := by
    refine ⟨lowerTrial p _,(20,11),by decide,?_⟩
    simp [Blind.read,trial,z,u,r,q,Blind.bits]
    decide +kernel
  have prior := h.extend (j:=0) (fun _ l => by omega) (t:=11) (by decide)
  have w : Blind.request (trial x 4 false) 0=true := by
    simp [Blind.request,Blind.decode,Blind.data,Blind.choose,trial,q]
  rw [←h.reads] at w
  exact ⟨(Canal.atZero _).mpr ((h.test (j:=0) (fun i l => by omega)).mpr w),
    fun i l a => prior _ l ((Canal.atZero _).mp a)⟩

theorem suppressed (p : sim.Rel s x) (m : model.marked s) : Locked (trial x 4 true) 0 0 := by
  refine ⟨lowerTrial p _,1532,by decide +kernel,?_⟩
  have tab : ∀ k : Fin 11,(1532:Nat).testBit k.val=
      if (0:Int)+1+↑k.val=4 then true else (0x405f4:Nat).testBit k.val := by decide +kernel
  rcases p with ⟨a,j,e,rfl,rfl⟩
  intro i l
  have z := activeOnset e m i (by omega)
  rw [trial]
  have w := tab ⟨i,l⟩
  simp only [z] at w
  exact w

theorem delayed (p : sim.Rel s x) : Clear (trial x 4 true) 13 := by
  by_cases m : model.marked s
  · exact fun i _ u => (suppressed p m).forever 0 i ((Canal.atZero _).mp u)
  have h : x 4=true := by
    cases v : x 4
    · exact (m ((markedNow p).mp v)).elim
    rfl
  rw [←h,identity]
  rcases p with ⟨a,j,e,rfl,rfl⟩
  exact clear e m

theorem control (p : sim.Rel s x) (v : Bool) :
    Watched.alarm.fires (run (trial x 4 (!v)) 11) ↔ v=true := by
  cases v with
  | true => exact ⟨fun _ => rfl,fun _ => (forced p).1⟩
  | false => exact ⟨fun f => (delayed p 11 (by decide) f).elim,fun f => by contradiction⟩

theorem killed (p : sim.Rel s x) (m : model.marked s) :
    ¬Watched.alarm.eventually (trial x 4 true) := by
  rintro ⟨i,u⟩
  exact (suppressed p m).forever 0 i ((Canal.atZero _).mp u)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
