import Rule30.QueueDialSweepStation

/-! A single change at either tip on any even branch kills every future report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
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
open HiddenTile
set_option maxRecDepth 4096


open Frontier (flight cut)
open Strike (pick)
variable (w : Word) (b : Bool) (u : Nat) (r : Int)
def tickAt (n u : Nat) := pick n+u
def placeAt (n u : Nat) (r : Int) := point n (tickAt n u) r
def edited := Copper.flip (movie w b (tickAt w.length u)) (placeAt w.length u r)
def test (t : Nat) := if t<tickAt w.length u then movie w b t else run (edited w b u r) (t-tickAt w.length u)
def changed : Row := fun i => edited w b u r (placeAt w.length u i)

theorem single : changed w b u r=Copper.flip (frame (line w b) (tickAt w.length u)) r := by
  funext i
  have e : placeAt w.length u i=placeAt w.length u r ↔ i=r := by unfold placeAt point;omega
  simp only [changed,edited,Copper.flip,e]
  simp only [placeAt,observe]

theorem physical (t : Nat) (i : Int) :
    run (edited w b u r) t (point w.length (tickAt w.length u+t) i)=frame (changed w b u r) t i := by
  have h : changed w b u r=Copper.place (edited w b u r) (↑(tickAt w.length u)-shift w.length) := by
    funext k
    rw [changed,placeAt,point,Copper.place]
    congr 1;omega
  rw [h,frame,Copper.translate,point];congr 1;omega

variable (v : u≤flight w.length) (s : r=tip u ∨ r=tip u+1) (h : Parity.bit w b=false)
include h in
theorem clear (i : Int) (l : cut w.length≤i) (g : i≤tip u+1) :
    frame (line w b) (tickAt w.length u) i=false := by
  have a := (Frontier.advance (Frontier.initial w b) u).1.1
  rw [h] at a
  rw [tickAt,wave _ _ _ _ l]
  exact a i (by unfold tip at g;unfold Frontier.lead;simp;omega)

include v s in
theorem stock (i : Int) (l : i<cut w.length) :
    frame (changed w b u r) (flight w.length-u) i=plate w.length i := by
  rw [←lowerAt w b _ l,←(duration _).2,show pick w.length+flight w.length=
    tickAt w.length u+(flight w.length-u) by unfold tickAt;omega,Ruler.add,single,frame,frame]
  apply light_cone
  intro j _ g
  rw [Copper.flip,if_neg (by unfold cut at l;unfold tip at s;omega)]

include v s h in
theorem flipped :
    leads (frame (changed w b u r) (flight w.length-u)) (cut w.length)=true := by
  have e : cut w.length=tip u-2*↑(flight w.length-u) := by unfold cut tip;omega
  rw [e,carry]
  · have a : changed w b u r r=true := by
      rw [single,Copper.flip,if_pos rfl,clear _ _ _ h _ (by rw [e];omega) (by omega)]
      rfl
    rcases s with p|p <;> rw [p] at a <;> simp [leads,p,a]
  intro i l g
  rw [single,Copper.flip,if_neg (by omega),clear _ _ _ h _ (by omega) (by omega)]

def lag (n u : Nat) := flight n-u+2

include v in
theorem time : tickAt w.length u+lag w.length u=contact w.length := by
  unfold tickAt lag contact;rw [←(duration _).2];omega

include v s h in
theorem receiver :
    Coupler.Panel (run (edited w b u r) (lag w.length u)) (hub w.length) ∧
    run (edited w b u r) (lag w.length u) (hub w.length+31)=true := by
  have m := feed (stock w b u r v s)
  rw [flipped w b u r v s h,←Ruler.add,←lag] at m
  have e := time w u v
  constructor
  · apply (atHub w b).free
    intro i l
    let j := i-↑(contact w.length)+shift w.length
    have a : point w.length (contact w.length) j=i := by unfold point j;omega
    have p : j<mouth w.length := by have t := geometry w.length;unfold point j at *;omega
    rw [←a,observe,←e,physical,e]
    have d := (fitted w.length).lower (y:=input w b) (by
      intro k f
      exact lowerAt _ _ _ (by unfold mouth at f;omega))
    rw [contact,Ruler.add,←input,d.2 _ p,lag,Ruler.add]
    exact ((fitted w.length).lower (y:=frame (changed w b u r) (flight w.length-u)) (by
      intro k f
      exact stock _ _ _ _ v s _ (by unfold mouth at f;omega))).2 _ p
  rw [←geometry,←e,physical]
  exact m.2


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
