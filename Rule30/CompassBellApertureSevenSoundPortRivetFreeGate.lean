import Rule30.CompassBellApertureSevenSoundPortRivetFreeLast

/-! At the contact the generated first bit is duplicated, and a
low first bit forces the fourth bit high. On these inputs the
physical five-tick rule reduces to a two-input test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

structure Face (x : Row) : Prop where
  left : Has x (-9) 10 471
  equal : x 1=x 2
  shield : x 1=false → x 4=true

structure Report (y : Row) (a b : Bool) : Prop where
  due : Frame y 25
  priority : y (-1)=(!a)
  out : y 0=(!check a b)
  hit : alarm y=check a b

variable {x y : Row} {t : Nat} {a b : Bool}

theorem Frame.slot (h : Frame x 25) :
    gate x=true ∧ strike x=true ∧ x (-3)=false ∧ x (-2)=false := by
  have a : strike x=true := h.2
  have e := a
  simp [strike,narrow] at e
  exact ⟨h.1,a,e.1.2,e.2⟩

theorem Frame.read (h : Frame x 25) : alarm x=(!x 0) := by
  simp [alarm,h.slot.2.2.1,h.slot.2.2.2]

theorem Report.normal (h : Report x a b) (q : check a b=false) : Healthy x 25 :=
  ⟨h.due,fun _ _=>by simp [h.out,q]⟩

theorem contact (h : Entry x) : Face (run x 20) := by
  have shape : ∀z : Fin 128, (front 20).testBit z.val=true →
      z.val.testBit 0=z.val.testBit 1 ∧ (z.val.testBit 0=false → z.val.testBit 3=true) := by
    decide +kernel
  obtain ⟨a,b⟩ := arriving h (show 20≤20 by decide)
  have m := shape ⟨_,bound _⟩ b
  change (low (run x 20)).testBit 0=(low (run x 20)).testBit 1 ∧
      ((low (run x 20)).testBit 0=false → (low (run x 20)).testBit 3=true) at m
  rw [record _ 0 (by decide),record _ 1 (by decide),record _ 3 (by decide)] at m
  exact ⟨slab a,m.1,m.2⟩

theorem Face.logic (h : Face x) : answer x=(!ask x) ∧ rank x=(!x 1) := by
  have e := h.shield
  simp only [answer,ask,test,check,rank,←h.equal]
  cases g : x 1 <;> simp [g] at e ⊢
  simp [e]

theorem Face.report (h : Face x) : Report (run x 5) (x 1) (x 3) := by
  have d := late h.left (show 5≤5 by decide)
  obtain ⟨a,b⟩ := respond h.left
  obtain ⟨m,n⟩ := h.logic
  exact ⟨d,b.trans n,a.trans m,by rw [Frame.read d,a,m,Bool.not_not];rfl⟩

theorem silence (h : Entry x) (l : t<25) : Healthy (run x t) t := by
  by_cases v : t<20
  · exact early h v
  obtain ⟨u,rfl⟩ : ∃u:Nat, t=20+u := ⟨t-20,by omega⟩
  have k := (contact h).left
  rw [run_add]
  exact ⟨late k (by omega),fun e=>by rw [pending k (by omega)] at e;cases e⟩

theorem judge (h : Entry x) : Report (run x 25) (run x 20 1) (run x 20 3) := by
  have q := (contact h).report
  rw [←run_add] at q
  exact q

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
