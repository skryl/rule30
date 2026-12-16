import Rule30.QueueVetoFrontSender

/-! A single spatial marker, checked continuously from
initialization. The quiet branch retains its heartbeat. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (p : Route) (w : Word) (b : Bool)

theorem spare : (p w b).tick<report p w b := by unfold report;omega

theorem hitAt (t : Nat) :
    Watched.alarm.fires (run (start p w b) t) ↔ hit (run (bare p w b) t) (site p w b) := by
  rw [atZero]
  simp only [start,hit,Copper.translate,Int.add_zero,Int.zero_add]

theorem prior (t : Nat) (l : t<(p w b).tick) : ¬Watched.alarm.fires (run (start p w b) t) := by
  rw [hitAt]
  obtain ⟨_,_,_,f⟩ := Copper.clean (signal p w b).1.1 (p w b).limited
  exact f t l

theorem rings (h : bit w b=false) : Watched.Control.First (start p w b) (report p w b) := by
  obtain ⟨a,c⟩ := signal p w b
  have q := (Copper.announce a (Copper.clean a.1 (p w b).limited) (c.trans h)).1
  exact ⟨(hitAt ..).mpr q.1,fun i g e => q.2 i g ((hitAt ..).mp e)⟩

theorem quiet (h : bit w b=true) (t : Nat) : ¬Watched.alarm.fires (run (start p w b) t) := by
  by_cases l : t<(p w b).tick
  · exact prior p w b _ l
  rw [hitAt]
  obtain ⟨a,c⟩ := signal p w b
  rw [show t=(p w b).tick+(t-(p w b).tick) by omega,run_add]
  exact (a.block (c.trans h)).1 _ _

theorem heartbeat : Failed (run (start p w b)) 0 ↔ bit w b=false := by
  obtain ⟨a,c⟩ := signal p w b
  rw [start,Copper.centered,site,Copper.inTime a (Copper.clean a.1 (p w b).limited),c]

def hub (n : Nat) : Int := 41*↑(links n)

theorem panel : Coupler.Panel (contact p w b) (hub w.length) := by
  have a := (signal p w b).1
  have e : site p w b+hub w.length=station p w b := by unfold site hub;omega
  constructor
  · intro i
    rw [contact,start,Copper.translate,show site p w b+(hub w.length-↑i)=
      station p w b-↑i by omega]
    exact a.1 i
  intro i l
  rw [contact,start,Copper.translate,show site p w b+(hub w.length+1+↑i)=
    station p w b+1+↑i by omega]
  exact a.2 i l

theorem silence {n : Nat} {x : Row} (g : Coupler.Panel x (hub n)) (a : x (origin n)=true)
    (i : Nat) : ¬Watched.alarm.fires (run x i) := by
  rw [atZero,show (0:Int)=hub n-41*↑(links n) by unfold hub;omega]
  exact (g.block a).1 _ _

theorem ignition {n : Nat} {x : Row} (g : Coupler.Panel x (hub n)) (a : x (origin n)=false) :
    Watched.Control.First x (72+129*links n) := by
  have f := (g.send a (links n)).1
  rw [show hub n-41*↑(links n)=0 by unfold hub;omega] at f
  exact ⟨(atZero ..).mpr f.1,fun i l z => f.2 i l ((atZero ..).mp z)⟩

end Rule30.QueueVeto.Frontier
