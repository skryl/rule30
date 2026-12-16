import Rule30.QueueDialStrikeClock

/-! A diagnostic intervention on the true generated head reverses the relay while retaining every lower cell. The unmodified run has no such intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

variable (w : Word) (b : Bool)
def edited := Copper.flip (movie w b (pick w.length)) (tapAt w.length)
def test (t : Nat) := if t<pick w.length then movie w b t else run (edited w b) (t-pick w.length)
def changed : Row := fun i => edited w b (point w b (pick w.length) i)

theorem single : changed w b=Copper.flip (input w b) (low w b+8) := by
  funext i
  have a : low w b+8=Frontier.pin w b := by unfold low;omega
  have e : point w b (pick w.length) i=tapAt w.length ↔ i=Frontier.pin w b := by
    rw [←(geometry w b).1,point,point];omega
  simp only [changed,edited,Copper.flip,e,observe,a,input]

theorem noOld (m j : Nat) (v : Word) :
    ¬parse (clock w b) m (changed w b) j (false::v)=true := by
  have e : (clock w b).E+pick w.length=age (Frontier.command w.length) [false] := by
    change Frontier.Uniform.epoch w.length+_=_
    rw [priced,age,show Binary.body [false]=1 from rfl,Nat.mul_comm 7];rfl
  have g : (clock w b).tap (Frontier.command w.length+1)=Frontier.pin w b := tap w b
  apply Binary.noHead e
  rw [read,single,g,show low w b+8=Frontier.pin w b by unfold low;omega,←input]
  constructor
  · simp [Copper.flip]
  intro i l
  rw [Copper.flip,if_neg (by omega)]

theorem physical (t : Nat) (i : Int) :
    run (edited w b) t (point w b (pick w.length+t) i)=frame (changed w b) t i := by
  have h : changed w b=Copper.place (edited w b) (↑(pick w.length)-shift w b) := by
    funext k
    rw [changed,point,Copper.place]
    congr 1;omega
  rw [h,frame,Copper.translate,point];congr 1;omega

theorem receiver :
    Coupler.Panel (run (edited w b) 6) (hub w.length) ∧
    run (edited w b) 6 (hub w.length+31)= !Parity.bit w b := by
  have h := (strip w b).edit
  have t : point w b (pick w.length+6) (low w b)=hub w.length+31 := (geometry ..).2
  constructor
  · apply (atHub w b).free
    intro i l
    let r := i-↑(contact w.length)+shift w b
    have a : point w b (contact w.length) r=i := by unfold point r;omega
    have u : r<low w b := by change point w b (contact w.length) _=_ at t;unfold point at *;omega
    rw [←a,observe,contact,physical,single,h.2.2 _ u,input,←Ruler.add]
  rw [←t,physical,single,h.2.1,input,←Ruler.add,←contact,←output,atSocket]

theorem editEarly (t : Nat) (l : t<contact w.length) :
    ¬hit (test w b t) 0 := by
  by_cases h : t<pick w.length
  · rw [test,if_pos h]
    have g := Copper.clean (atHub w b).1 (by unfold links;omega : contact w.length<links w.length)
    obtain ⟨_,_,_,a⟩ := g
    rw [show hub w.length-41*↑(links w.length)=0 by unfold hub;omega] at a
    exact a _ l
  have m : 6<links w.length := by unfold links contact;omega
  obtain ⟨_,_,_,z⟩ := Copper.clean (receiver w b).1.1 m
  rw [show hub w.length-41*↑(links w.length)=0 by unfold hub;omega] at z
  rw [test,if_neg h]
  exact z _ (by unfold contact at l;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
