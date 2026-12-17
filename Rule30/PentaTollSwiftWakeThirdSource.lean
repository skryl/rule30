import Rule30.PentaTollSwiftWakeThirdCertificate

/-!
Start with any row agreeing with the two-literal input through
column 114. The entire east is free. After a time shift of at
most fifteen ticks the first two moving digits and the new
separator are fixed without any hypothesis on the eastern data.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def delay (b c : Bool) := 610+5*Adder.Count.value b c
def beginAt (x : Row) (b c : Bool) := ray x (delay b c)
def Initial (x : Row) (b c : Bool) := Agree 114 x (Adder.input b c)

def Lanes (x : Row) :=
  Phase x 91 0 (lane 20 63550) ∧ At x 114 0 (nil 20,lane 20 1006632)

def Settled (x : Row) :=
  Phase x 91 0 (lane 20 63550) ∧ Phase x 114 0 (lane 20 1006632) ∧
    At x 842462 16846960 (lane 20 107781,nil 20)

variable {x : Row} {b c : Bool}

theorem bounded (b c : Bool) : 610≤delay b c ∧ delay b c≤625 := by
  cases b <;> cases c <;> decide

theorem Initial.aligned (g : Initial x b c) : Lanes (beginAt x b c) := by
  have table : ∀ b c : Bool,∀ k : Fin 20,
      let t := 610+(delay b c+k.val-610)%20
      Adder.atRay b c t 91=(lane 20 63550).bit k.val ∧
      Adder.atRay b c t 114=(lane 20 1006632).bit k.val := by decide +kernel
  have al (t : Nat) (j : Int) (a : 0≤j) (l : j≤114) :
      ray (beginAt x b c) t j=Adder.atRay b c (610+(delay b c+t%20-610)%20) j := by
    have h := bounded b c
    rw [beginAt,←Carrier.add,(Agree.after g _) j l,Adder.settled _ _ (by omega) (by omega) (by omega),
      show (delay b c+t-610)%20=(delay b c+t%20-610)%20 by omega]
  refine ⟨fun t _ => ?_,fun t _ => ?_,fun t _ => ?_⟩
  · rw [al _ _ (by decide) (by decide)]
    simpa [lane] using (table b c ⟨t%20,by omega⟩).1
  · have h := bounded b c
    rw [beginAt,←Carrier.add,(Agree.after g _) _ (by decide)]
    exact (Adder.walls b c (by omega : 610≤delay b c+t)).1
  rw [al _ _ (by decide) (by decide)]
  simpa [lane] using (table b c ⟨t%20,by omega⟩).2

theorem Lanes.transmitted (g : Lanes x) : Settled x :=
  ⟨g.1,g.2.2,Packed.crossing g.2⟩

theorem Initial.transmitted (g : Initial x b c) : Settled (beginAt x b c) :=
  g.aligned.transmitted

theorem Settled.repeat (g : Settled x) {t : Nat} (l : 16846960≤t) :
    Agree 842462 (ray x (t+20)) (ray x t) := by
  intro i v
  have h := g.2.2.left (842462-i).toNat
  rw [show (842462:Int)-↑(842462-i).toNat=i by omega] at h
  rw [h.2 _ (by omega),h.2 _ l,Word.period]

theorem Settled.flip (g : Settled x) {t : Nat} (l : 16846960≤t) :
    ray x (t+20) 842463=(!ray x t 842463) := by
  have h := g.2.2.1.shift g.2.2.2 t l
  rw [show parity (lane 20 107781)=true by decide +kernel,Bool.xor_true] at h
  exact h

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
