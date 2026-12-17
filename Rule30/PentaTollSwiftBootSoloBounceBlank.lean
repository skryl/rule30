import Rule30.PentaTollSwiftBootSoloBounceGate

/-! The reflected device can start with only an eight-cell packet,
blank everywhere to its right. This test asks for two distinct
echoes of that packet, separated by a complete common reset. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def blank : Row := fun _=>false
def launch (b : Bool) := row b blank

theorem initial (b : Bool) (i : Int) (l : 8≤i) : launch b i=false := by
  rw [launch,row,make,if_neg (by omega),if_neg (by omega)]
  rfl

theorem input (i : Int) : launch false i≠launch true i ↔ i=2 ∨ i=4 ∨ i=6 := by
  simp only [launch,row,make]
  split
  · simp;omega
  split
  · rw [diff _ (by omega)];omega
  simp;omega

theorem signal {x : Row} {b : Bool} (h : ready x b) : run x 69538 3=read x := by
  have f := warm p.tape true (Attach.east (tail x))
  rw [←firstBoard h] at f
  have bridge (r : Row) (d : Bool) (g : Five.Held r p.tape (Eye.state true d)) :
      Five.Held r (p.join p.tape) (Key.burst.addr (true,d)) := ⟨g.base.trans p.steady,g.data⟩
  rw [show Attach.east (tail x) 0=read x from rfl] at f
  have r : Five.Held (run (tail x) 344) (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (Rule30.Penta.Toll.gate (Eye.flight p.tape))))
      (Key.burst.addr (true,read x)) := bridge _ _ f
  rw [Key.list,Five.Device.tape_append] at r
  have m := (meter r).1
  rw [tail,←run_add,←run_add] at m
  exact m

def levels (x : Row) (b : Bool) :=
  read x=true ∧ second x=(!b) ∧ read (run x 139074)=true ∧
    second (run x 139074)=true ∧ read (run x 278148)=(!b)

def Echo := ∀b,levels (finite 5 b blank) b

theorem Echo.raw (v : Echo) (b : Bool) : levels (launch b) b := by
  have f := v b
  simp only [launch,levels,read,tail,second,←run_add] at f ⊢
  rw [agrees 5 b blank 69193 220 (by omega),agrees 5 b blank 138730 220 (by omega),
    agrees 5 b blank (139074+69193) 220 (by omega),agrees 5 b blank (139074+138730) 220 (by omega),
    agrees 5 b blank (278148+69193) 220 (by omega)] at f
  exact f

theorem Echo.regain (v : Echo) (b : Bool) :
    ready (run (launch b) 139074) (!b) ∧ ready (run (launch b) 278148) true := by
  obtain ⟨f,g,r,s,_⟩ := v.raw b
  have z := recover (start b blank) f
  rw [show second (row b blank)=(!b) from g] at z
  have y := recover z r
  rw [←run_add,show 139074+139074=278148 by decide,←launch,s] at y
  exact ⟨z,y⟩

theorem Echo.common (v : Echo) (i : Int) (l : i<8) :
    run (launch false) 278148 i=run (launch true) 278148 i :=
  (copy (v.regain false).2 i l blank).trans (copy (v.regain true).2 i l blank).symm

theorem Echo.lamp (v : Echo) (b : Bool) :
    let x := launch b
    run x 1 3=b ∧ run x 69538 3=true ∧ run x 139075 3=(!b) ∧
      run x 208612 3=true ∧ run x 278149 3=true ∧ run x 347686 3=(!b) := by
  obtain ⟨f,_,r,_,u⟩ := v.raw b
  obtain ⟨z,y⟩ := v.regain b
  have first := signal (start b blank)
  have a := (emit z).1
  have c := signal z
  have d := (emit y).1
  have e := signal y
  rw [←run_add] at a d
  rw [←run_add,r] at c
  rw [←run_add,u] at e
  exact ⟨(emit (start b blank)).1,first.trans f,a,c,d,e⟩

theorem Echo.first (v : Echo) :
    ∃i,(i=2 ∨ i=4 ∨ i=6) ∧ returns (launch false) (launch true) i := by
  have f := (v.raw false).1.trans (v.raw true).1.symm
  have z : second (launch false)≠second (launch true) := by
    rw [(v.raw false).2.1,(v.raw true).2.1];decide
  obtain ⟨i,g,r⟩ := via (Pulse.common (start false blank) (start true blank) f) z
  exact ⟨i,(input _).mp g,r⟩

theorem Echo.last (v : Echo) :
    ∃i j,(i=2 ∨ i=4 ∨ i=6) ∧ 8≤j ∧ j≤69413 ∧
      EyeLatch.Trail (launch false) (launch true) i 278148 j ∧
      EyeLatch.Trail (run (launch false) 278148) (run (launch true) 278148) j 69193 220 := by
  have d : read (run (launch false) 278148)≠read (run (launch true) 278148) := by
    rw [(v.raw false).2.2.2.2,(v.raw true).2.2.2.2];decide
  rw [read,read,tail,tail] at d
  obtain ⟨j,t,a⟩ := EyeLatch.follows d
  obtain ⟨i,g,r⟩ := EyeLatch.follows t
  have l : ¬j<8 := fun h=>t (v.common j h)
  have := EyeLatch.bounds a
  exact ⟨i,j,(input _).mp g,by omega,by omega,r,a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
