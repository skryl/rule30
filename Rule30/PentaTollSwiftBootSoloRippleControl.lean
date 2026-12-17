import Rule30.PentaTollSwiftBootSoloRippleRoute

/-! The two initial rows differ only at site 30. Through six
later pickups they agree on the entire western side up to and
including the pickup site. The seventh pickup determines whether
the zero signal appears on the fourth digit pair. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def offered := [(false,true),(true,false),(true,true),(true,true)]
def onRow := row false pin
def offRow := row false blank
def control := levels (trial 4 false blank) offered

theorem initial (i : Int) : onRow i≠offRow i ↔ i=30 := by
  simp only [onRow,offRow,row,make,pin,blank]
  split
  · simp;omega
  split
  · simp;omega
  simp

theorem control.stops (g : control) :
    Valid offRow (code (pack 1 0)) 3 ∧ ¬Valid offRow (code (pack 1 0)) 4 := by
  have a := start false blank
  have m := (finite false blank offered).mp g
  have v : levels offRow [(false,true),(true,false),(true,true)] :=
    ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2.1,True.intro⟩
  have f := reads a.1 v (code (pack 1 0))
  have r := reads a.1 m (code (pack 1 0))
  rw [a.2.1] at f r
  exact ⟨f.mpr (by decide +kernel),fun e=>(by decide +kernel : ¬Ripple.pass true (code (pack 1 0)) offered=true) (r.mp e)⟩

theorem control.off (g : control) : slot offRow 7=true := by
  have m := slotAt ((finite false blank offered).mp g) 7 (by decide)
  exact (Option.some.inj m).symm

theorem control.silent (g : control) : run offRow 486763 3=false := by
  have k : marker offRow 3=true := by rw [markSlot];exact g.off
  have f : Active offRow := (start false blank).1
  have a := (status (activeAt f 3)).2.2
  rw [show 486763=139074*3+69541 by decide,←when]
  rw [lamp,a]
  change (_ && !marker offRow 3)=false
  rw [k,Bool.not_true,Bool.and_false]

theorem test.on (h : test) : slot onRow 7=false := by
  have m := slotAt ((finite false pin ordered).mp h) 7 (by decide)
  exact (Option.some.inj m).symm

theorem test.early (h : test) (g : control) (j : Nat) (l : j<7) :
    slot onRow j=slot offRow j := by
  have s : ∀i : Fin 7,(flat ordered)[i.val]?=(flat offered)[i.val]? := by decide +kernel
  have x := slotAt ((finite false pin ordered).mp h) j (by change j<2*4;omega)
  have y := slotAt ((finite false blank offered).mp g) j (by change j<2*4;omega)
  exact Option.some.inj ((x.symm.trans (s ⟨j,l⟩)).trans y)

theorem test.west (h : test) (g : control) (j : Nat) (l : j<6) (i : Int) (k : i≤220) :
    run onRow (flight j) i=run offRow (flight j) i := by
  obtain ⟨a,b,_⟩ := start false pin
  obtain ⟨c,d,_⟩ := start false blank
  exact common a c (b.trans d.symm) j (fun t u=>h.early g t (by omega)) i k

theorem test.routes (h : test) (g : control) (j : Nat) (l : j<6) :
    trackVia onRow offRow 30 (flight j) 486415 := by
  obtain ⟨a,b,_⟩ := start false pin
  obtain ⟨c,d,_⟩ := start false blank
  have m : slot onRow 7≠slot offRow 7 := by rw [h.on,g.off];decide
  exact travels (n:=6) a c (b.trans d.symm) initial (h.early g) m j l

theorem test.switch (h : test) (g : control) :
    run onRow 486763 3=true ∧ run offRow 486763 3=false ∧
      trackVia onRow offRow 30 416878 486415 :=
  ⟨h.transfer.2.2.2.2.1,g.silent,h.routes g 5 (by decide)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total
