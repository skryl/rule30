import Rule30.WatchHeadCanalTwinNorTiming

/-! The controller knows the instructions and their number.
The physical site −3 receiver is independent of both and needs
neither the starting bits nor the length of the computation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan
open Twin (Bits)
open ForwardLoom.Braid (view)
open ForwardLoom.Braid.Trio (stored)
open Write (Program eval)
open Meter.Thirteen
set_option Elab.async false

def links (k m : Nat) := Tempo.links m (Write.duration k+164)
def base (k m : Nat) := Tempo.station (links k m)
def start (k m : Nat) := base k m+95+99*↑k
def outlet (k m : Nat) := Trip.outlet (base k m)

def install (p : Program) (z : Bits) (e : Row) (m : Nat) :=
  view (Twin.attach (stack (outlet p.length m) p) z e) (-start p.length m)

variable {x : Row} {p q : Program} {z : Bits} {m : Nat} {d : Int}

theorem mounted (p : Program) (z : Bits) (e : Row) (m : Nat) :
    Loaded (install p z e m) (start p.length m) (outlet p.length m) p z := by
  have a : view (install p z e m) (start p.length m)=
      Twin.attach (stack (outlet p.length m) p) z e := by
    funext j
    rw [install,view,view,show -start p.length m+(start p.length m+j)=j by omega]
  rw [Loaded,a];exact Twin.mounted _ _ _

theorem Loaded.finish (h : Loaded x (d+95+99*↑p.length) (Trip.outlet d) p z) :
    Dial.Start (run x (Write.duration p.length)) d (Dial.input (eval p z)) := by
  have a := Loaded.follow (p:=p) (q:=[]) (by rw [List.append_nil];exact h)
  rw [Write.site,show d+95+99*↑p.length-99*↑p.length=d+95 by omega] at a
  have w (u : Bits) : Dial.bits (Dial.input u)=u := by simp [Dial.bits,Dial.input]
  rw [Dial.Start,w]
  exact a

theorem launch (p : Program) (z : Bits) (e : Row) (m : Nat) :
    Dial.Start (run (install p z e m) (Write.duration p.length)) (base p.length m)
      (Dial.input (eval p z)) :=
  (mounted p z e m).finish

theorem executes (p : Program) (z : Bits) (e : Row) (m : Nat) :
    Dial.Executes (run (install p z e m)) (Write.duration p.length) (links p.length m)
      (Dial.input (eval p z)) :=
  Dial.natural (launch p z e m) (Tempo.space m _)

theorem inputs (p : Program) (z w : Bits) (e : Row) (m : Nat) (j : Int)
    (a : j≠start p.length m+10) (b : j≠start p.length m+6) :
    install p z e m j=install p w e m j := by
  simp only [install,view,Twin.attach]
  split
  · rfl
  split
  · have h : ∀u v i l : Bool,∀s : Fin 11,s.val≠10 → s.val≠6 →
        (stored u v true).testBit s.val=(stored i l true).testBit s.val := by decide +kernel
    have c : (-start p.length m+j).toNat ≠ 10 := by omega
    have d : (-start p.length m+j).toNat ≠ 6 := by omega
    exact h z.1 z.2 w.1 w.2 ⟨(-start p.length m+j).toNat,by omega⟩ c d
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
