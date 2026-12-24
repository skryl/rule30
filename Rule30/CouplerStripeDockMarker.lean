import Rule30.CouplerStripeDockPatch

/-! The very first six-cell marker occurs at count zero.
Its first bit selects the physical delay of the next movement. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Packet (Has)

private theorem verify : ∀c d : Bool,∀v : Fin 4,∀j : Fin 7,
    let y := Packet.evolve (localCode (c,d) v.val) j.val%64
    if j.val=6 then y=labelOf (c,d) else y≠18 ∧ y≠23 := by decide +kernel

def dateOf (N q : Nat) := 20+shift N q

def firstBit (x : Row) (t : Nat) := run x t (↑t-2)

def moved (x : Row) (t d : Nat) :=
  run x (t+d) (↑t-7)=false ∧ run x (t+d) (↑t-6)=true

structure Marker (x : Row) (t : Nat) (s : Bits) : Prop where
  seen : label x t=labelOf s
  early : ∀j<t,¬Hit (label x j)
  bit : firstBit x t=(!s.1)
  exit : ∀d≤8,moved x t d ↔ pause (firstBit x t)≤d

variable {p : Code} {N q : Nat}

theorem window (g : p 0=pair) (h : First (Relay.tail p 0) (slot N q))
    (v : Period pair 0 N) (d : Nat) (l : d≤6) :
    let y := label (field p 0) (turn N q+d)
    if d=6 then y=labelOf (p (0+1+slot N q)) else y≠18 ∧ y≠23 := by
  have a := wait (m:=0) h
  rw [g,←timing] at a
  have b : Prepared (current (field p 0) (shift N q)) 0 :=
    a.returns v _ (Nat.le_refl _)
  obtain ⟨z,e⟩ := cone b (incoming g h)
  dsimp only
  rw [turn,lateLabel,six (e.after d (by omega : 6+2*d≤18))]
  exact verify _ _ z ⟨d,by omega⟩

theorem issue (g : p 0=pair) (h : First (Relay.tail p 0) (slot N q))
    (v : Period pair 0 N) :
    Marker (field p 0) (dateOf N q) (p (0+1+slot N q)) := by
  have a := wait (m:=0) h
  rw [g,←timing] at a
  have t := execute h (show Period (p 0) 0 N by rw [g];exact v)
  rw [g] at t
  have e : dateOf N q=turn N q+6 := by unfold dateOf turn;omega
  let s := p (0+1+slot N q)
  have c := t.count q (Nat.le_refl _)
  rw [reply,if_pos rfl] at c
  have y : result pair s=(!s.1) := by unfold result pair;cases s.1 <;> rfl
  have bit : firstBit (field p 0) (dateOf N q)=(!s.1) := by
    have z := (c.tests (steps 0) (Nat.le_refl _)).2
    rw [actual,Splice.position] at z
    rw [firstBit,e,turn,show 14+shift N q+6=14+shift N q+clock (steps 0) from rfl,
      show (↑(14+shift N q+clock (steps 0):Nat):Int)-2=
        ↑(24+12*0:Nat)-↑(clock (steps 0))+↑(shift N q) by unfold clock steps;omega]
    exact z.trans y
  refine ⟨?_,?_,bit,?_⟩
  · rw [e]
    exact window g h v 6 (by decide)
  · intro j l
    by_cases r : j≤turn N q
    · have k : p 1=(false,false) := h.before 0 h.positive
      exact noLabel g k a j r
    let d := j-turn N q
    have b : d<6 := by unfold d;omega
    have z := window g h v d (by omega)
    dsimp only at z
    rw [if_neg (by omega),show turn N q+d=j by unfold d;omega] at z
    exact fun u => u.elim z.1 z.2
  intro d l
  have b := physical c d l
  rw [y] at b
  unfold pulse head turn at b
  dsimp only at b
  rw [moved,bit,e,turn,show 14+shift N q+6=14+shift N q+clock (steps 0) from rfl,
    show (↑(14+shift N q+clock (steps 0):Nat):Int)-7=
      2*↑(5+steps 0:Nat)+1+↑(shift N q) by unfold clock steps;omega,
    show (↑(14+shift N q+clock (steps 0):Nat):Int)-6=
      2*↑(5+steps 0:Nat)+1+↑(shift N q)+1 by unfold clock steps;omega]
  exact b

end Rule30.WriteChain.Dock
