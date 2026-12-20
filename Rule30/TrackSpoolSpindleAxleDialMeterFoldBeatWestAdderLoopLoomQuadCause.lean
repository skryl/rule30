import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadFinite

/-! At any completed gate cut, replace only the physical high register.
    The same downstream gates now receive the replacement bit. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
set_option maxRecDepth 6600
set_option maxHeartbeats 2600000

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {s v : Program} {a : Gate}

theorem Slot.resume (g : Slot x t j p r) (d : Bool) :
    Slot (alter x t (j+16) d) 0 j p ⟨r.lo,d⟩ := by
  have z := sites x t (j+16) d
  have k : Carrier.Agree j (ray (alter x t (j+16) d) 0) (ray x t) :=
    fun i l=>z.2 i (by omega)
  constructor
  · intro i
    rw [←g.stream,port,port]
    have w := k.after i
    rw [←Carrier.add,←Carrier.add] at w
    exact Prod.ext (w _ (by omega)) (w _ (by omega))
  have u := g.data
  simp only [sample,read8,read4,packed,high,low,entry,acc,Prod.mk.injEq] at u ⊢
  rw [show j+8+4+4=j+16 by omega,z.1]
  simp (disch:=omega) only [z.2]
  exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,trivial⟩

theorem Slot.diagnostic (g : Slot x t j (controls (s++v) p) r) (d : Bool) :
    let n := t+84*s.length
    let k := j+36*(s.length:Int)
    let i := k+16-↑n
    let h := runGates s r
    let y := Guard.trial x n i d
    let b := runGates v ⟨h.lo,d⟩
    let q := i-48*(v.length:Int)
    Rule30.run x n i=h.hi ∧ y i=d ∧
    (∀u,u≠i → y u=Rule30.run x n u) ∧
    Rule30.run y (84*v.length) (q-8)=b.lo ∧ Rule30.run y (84*v.length) q=b.hi := by
  rw [join] at g
  have z := g.program
  have f := ((z.resume d).program).raw
  rw [Nat.zero_add,location,location] at f
  refine ⟨z.raw.2,if_pos rfl,fun _ e=>if_neg e,?_⟩
  dsimp only
  rw [show j+36*↑s.length+16-↑(t+84*s.length:Nat)-48*↑v.length-8=
        j+36*↑s.length+36*↑v.length+8-↑(t+84*s.length+84*v.length:Nat) by omega,
      show j+36*↑s.length+16-↑(t+84*s.length:Nat)-48*↑v.length=
        j+36*↑s.length+36*↑v.length+16-↑(t+84*s.length+84*v.length:Nat) by omega]
  exact f

theorem Slot.switch (g : Slot x t j (drive a p) r) :
    let i := j+16-↑t
    let y := Guard.trial x t i (!r.hi)
    let u := i-48
    (Rule30.run y 84 u≠Rule30.run x (t+84) u ↔ a.high r.lo false≠a.high r.lo true) := by
  have w := g.gate.raw.2
  have v := (g.resume (!r.hi)).gate.raw.2
  rw [ray] at w
  rw [Nat.zero_add,location] at v
  dsimp only
  rw [show j+16-↑t-48=j+36+16-↑(t+84:Nat) by omega,w,v,apply,apply]
  cases h : r.hi <;> simp [h,ne_comm]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
