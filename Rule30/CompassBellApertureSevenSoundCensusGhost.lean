import Rule30.CompassBellApertureSevenSoundCensusEdit

/-! A high contact can be a decoy. It parses as the empty
tape at the expected address during productive work on an
entirely different command. The physical filter rejects it. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)

variable (v : Bits) (b : Bool)

theorem notScheduled (h : ¬Power (number v b)) (i : Nat) : start v b i≠time v := by
  obtain ⟨j,_,_,_,_,_,_,l,r⟩ := crossing v b h
  by_cases p : i<j
  · have := increasing v b (laterLive v b h j) p;omega
  by_cases q : j+1<i
  · have := increasing v b (laterLive v b h i) q;omega
  obtain g|g : i=j ∨ i=j+1 := by omega
  · rw [g];omega
  rw [g];omega

theorem emptyAt (e : b=parity v) :
    let c := clock v b
    c.parse (c.row (wait v)) (3*index v.length) []=true ∧
    run (code.row (b::v)) (time v) (pin v)=true :=
  ⟨((clock v b).parsed (canonical v b e) ..).mpr ⟨rfl,rfl⟩,
    (Census.read v b).trans ((Census.select v b).mpr e)⟩

theorem ghost (h : ¬Power (number v b)) (e : b=parity v) :
    let c := clock v b
    let x := code.row (b::v)
    c.parse (c.row (wait v)) (3*index v.length) []=true ∧
    run x (time v) (pin v)=true ∧
    (∀i,start v b i≠time v) ∧
    (filter v.length).eval (input v)=false ∧
    Rings x ∧ ¬Two.alarm.eventually x ∧ ¬alarmBit.eventually x := by
  have f := emptyAt v b e
  have a := Shell.silent (no v b h)
  rw [←encoded] at a
  refine ⟨f.1,f.2,notScheduled v b h,?_,a,fun p => h ((verdict v b).1.mp p),a.safe.1⟩
  apply Bool.eq_false_iff.mpr
  intro u
  exact h ((decomposed v b).mpr ⟨e,(predicate v).mp u⟩)

theorem contactIff :
    let x := code.row (b::v)
    let c := clock v b
    (alarmBit.eventually x ↔
      c.parse (c.row (wait v)) (3*index v.length) []=true ∧
      (∃i,Live v b i ∧ start v b i=time v)) := by
  constructor
  · intro g
    have h := (verdict v b).2.mp g
    exact ⟨(emptyAt v b (evenCount v b h)).1,_,liveTo v b,stopTime v b h⟩
  rintro ⟨_,i,_,l⟩
  exact (verdict v b).2.mpr (Classical.byContradiction fun h => notScheduled v b h i l)

end Rule30.Watched.Control.Seven.Edge.Sound.Census
