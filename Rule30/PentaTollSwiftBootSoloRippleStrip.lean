import Rule30.PentaTollSwiftBootSoloRippleRun
import Rule30.PentaTollEyePair

/-! The raw input of any reflected packet is readable separately
on each of thirteen neighboring sites. Most require a single
sample. On site 5 the input is the XOR of two samples. The
same bit is also present earlier on site 220. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

abbrev Site := Fin 13
def position (i : Site) : Int := i.val-6
def delay (i : Site) : Nat := [13,12,11,9,8,5,4,3,0,1,0,0,0][i.val]!
def reverse (i : Site) : Bool := [false,true,true,false,false,false,false,
  true,true,false,false,false,true][i.val]!
def sample (x : Row) (i : Site) :=
  run x (delay i) (position i) ^^ (if i.val=11 then run x 2 (position i) else reverse i)

def trace (q r : Bool) (i : Site) (d : Nat) :=
  (evolve (Key.burst.packed (q,r)) d).testBit (i.val+13-d)

theorem decoding : ∀(q r : Bool) (i : Site),
    delay i≤i.val+13 ∧ delay i+i.val≤13 ∧
    (trace q r i (delay i) ^^ (if i.val=11 then trace q r i 2 else reverse i))=r := by
  decide +kernel

variable {x y : Row} {q r : Bool}

theorem decoded (v : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (q,r)))
    (i : Site) : sample x i=r := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) v.base
  have e : Has x (-19) 19 Key.burst.code := a.1
  have g := e.append (m:=8) v.data
  have equal (d : Nat) (l : d≤i.val+13) (f : d+i.val≤13) :
      run x d (position i)=trace q r i d := by
    have h := g.after (m:=27-2*d) d (by omega) (i.val+13-d) (by omega)
    rw [show (-19:Int)+d+↑(i.val+13-d:Nat)=position i by unfold position;omega] at h
    exact h.symm
  obtain ⟨b,c,k⟩ := decoding q r i
  rw [sample,equal _ b c]
  refine Eq.trans ?_ k
  split
  · rw [equal _ (by omega) (by omega)]
  rfl

theorem strip (h : Active x) (i : Site) : sample x i=x 4 := by
  obtain ⟨u,b,v⟩ := h
  have f : Five.Held x p.tape (EyeLatch.address u b) := v
  have g : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (Rule30.Penta.Toll.gate (Eye.flight p.tape))))
      (Key.burst.addr (u,b)) := ⟨v.base.trans p.steady,v.data⟩
  rw [Key.list,Five.Device.tape_append] at g
  exact (decoded (q:=u) (r:=b) g i).trans (EyeLatch.read f).1.symm

theorem upstream (h : Active x) : flag x=run x 69193 220 := by
  have a := Attach.landed h.fly
  have f := warm p.tape (p.update (x 5) (x 4)) (Attach.east (run x 69193))
  rw [←a,←run_add] at f
  have m (z : Row) (u b : Bool) (g : Five.Held z p.tape (Eye.state u b)) : z 4=b :=
    (EyeLatch.read (q:=u) (b:=b) g).1
  rw [show 69193+344=69537 by decide] at f
  exact m _ _ _ f

def marker (x : Row) (j : Nat) := flag (state x j)

theorem activeAt (h : Active x) (j : Nat) : Active (state x j) := by
  rw [state,show 139074*j=69537*(2*j) by omega]
  exact h.always _

theorem siteAt (h : Active x) (j : Nat) (i : Site) :
    marker x j=(run x (139074*j+69537+delay i) (position i) ^^
      (if i.val=11 then run x (139074*j+69537+2) (position i) else reverse i)) := by
  rw [run_add x (139074*j+69537) (delay i),run_add x (139074*j+69537) 2,
    run_add x (139074*j) 69537]
  exact (strip (activeAt h j).advance.1 i).symm

theorem remote (h : Active x) (j : Nat) : marker x j=run x (139074*j+69193) 220 := by
  rw [marker,upstream (activeAt h _),state,←run_add]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
