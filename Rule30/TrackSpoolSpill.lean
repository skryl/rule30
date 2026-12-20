import Rule30.TrackSpoolPass

/-! Extra room for a second input pair. In the live branch this
pair is actually generated at tick 375. In the 00 branch that same
pair is vacant. Its Y marks and their two X child pairs also vanish
at 742 and 750, without reducing the observation capacity. -/
namespace Rule30.TrackSpool.Window
open Packet Frame
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2200

def occupied : Frame → Bool
  | again => false
  | _ => true
def deepSeed (u : Frame) := Plan.Packed.join 1 215 core (seed u)
def skip : Frame → Nat
  | again => 6
  | _ => 131
def deep (u : Frame) := evolve (deepSeed u) (delay u) >>> skip u
def marks : Frame → Nat
  | grow  => 0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739
  | stop  => 0x3f15707f6fd2a2e181987ec9316a1be8aa5c53801c3798cd1a8203210b97085dd1dbb6c66b80daedd009c885264d209ddda16a257d3850d5c0c390d4ae34e739ce739ce739ce739
  | one   => 0x4ed558e0bd0c0ebb786f88d831cd91a2b7232a441991a09db836e9662fba15c56093f21ee369debadcfc1ec934541b7ae784ca5f1c0ab6b58ab43e032ab4e739ce739ce739ce739
  | again => 0xf31edad657c3853a9cc2b7cc9440345c5f3eb8387a288124a62c08c01795ad99f90552badb1548284cc67d32f7dbcd4ce685777c8531da869e4fe456e6ba822d095e8afb959c1b7

theorem deepCheck (u : Frame) : evolve (deep u) 367 % 2^572=marks u := by
  cases u <;> decide +kernel

theorem opening (z : Int) (u : Frame) : Has (start z u) (z-702) 2205 (deepSeed u) := by
  have h : Has (start z u) (z-702) 215 core := by
    intro i l
    rw [periodic _ (by omega),start,if_neg (by omega),if_neg (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    omega
  have g := initial z u
  rw [show z-487=z-702+↑(215:Nat) by omega] at g
  exact h.append g

theorem entry (z : Int) (u : Frame) :
    Has (before z u) (origin z u-571) 1306 (deep u) := by
  have k : 1306+skip u+2*delay u≤2205 := by cases u <;> decide
  have h := (opening z u).after (delay u) k
  intro i l
  rw [deep,Nat.testBit_shiftRight,h _ (by omega),before,
    show z-702+↑(delay u)+↑(skip u+i)=origin z u-571+↑i from
      by cases u <;> simp only [delay,skip,origin,shift] <;> omega]

theorem extraStored (z : Int) (u : Frame) :
    Has (generated z u) (origin z u+367-571) 572 (marks u) := by
  have h := (entry z u).after (m:=572) 367 (by decide)
  intro i l
  rw [←deepCheck,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,h _ l,generated,
    show origin z u-571+↑(367:Nat)=origin z u+367-571 by omega]

def extraY (x : Row) (j : Int) :=
  (x (j-531),x (j-497),x (j-527),x (j-548),x (j-568))
def extraX (x : Row) (j : Int) :=
  (x (j-376),x (j-402),x (j-431),x (j-446))

def yBits (w : Nat) := (w.testBit 40,w.testBit 74,w.testBit 44,w.testBit 23,w.testBit 3)
def xBits (w : Nat) := (w.testBit 70,w.testBit 44,w.testBit 15,w.testBit 0)
def allY (v : Bool) := (v,v,v,v,v)
def allX (v : Bool) := (v,v,v,v)

theorem yBitsAt {x : Row} {j : Int} {w : Nat} (h : Has x (j-571) 572 w) :
    extraY x j=yBits w := by
  rw [yBits,h 40 (by decide),h 74 (by decide),h 44 (by decide),h 23 (by decide),h 3 (by decide),
    show j-571+↑(40:Nat)=j-531 by omega,show j-571+↑(74:Nat)=j-497 by omega,
    show j-571+↑(44:Nat)=j-527 by omega,show j-571+↑(23:Nat)=j-548 by omega,
    show j-571+↑(3:Nat)=j-568 by omega]
  rfl

theorem xBitsAt {x : Row} {j : Int} {w : Nat} (h : Has x (j-571) 572 w) :
    extraX (run x 8) (j-117)=xBits (evolve w 8) := by
  have g := h.after (m:=556) 8 (by decide)
  rw [xBits,g 70 (by decide),g 44 (by decide),g 15 (by decide),g 0 (by decide),
    show j-571+↑(8:Nat)+↑(70:Nat)=j-117-376 by omega,
    show j-571+↑(8:Nat)+↑(44:Nat)=j-117-402 by omega,
    show j-571+↑(8:Nat)+↑(15:Nat)=j-117-431 by omega,
    show j-571+↑(8:Nat)+↑(0:Nat)=j-117-446 by omega]
  rfl

theorem yOccupancy (z : Int) (u : Frame) :
    extraY (generated z u) (origin z u+367)=allY (occupied u) := by
  rw [yBitsAt (extraStored z u)]
  cases u <;> decide +kernel

theorem xOccupancy (z : Int) (u : Frame) :
    extraX (result z u) (origin z u+250)=allX (occupied u) := by
  have h := xBitsAt (extraStored z u)
  rw [show origin z u+367-117=origin z u+250 by omega,generated,←run_add] at h
  rw [result,show (375:Nat)=367+8 from rfl,h]
  cases u <;> decide +kernel

def remove (z : Int) (u : Frame) (p : Nat) :=
  run (setAt (before z u) (origin z u-p) false) 367

theorem removeBits (z : Int) (u : Frame) (p : Nat) (l : p≤571) :
    extraY (remove z u p) (origin z u+367)=yBits (evolve (markAt (deep u) (571-p) false) 367) := by
  have h := (rewriteAt (entry z u) (571-p) false).after (m:=572) 367 (by decide)
  rw [show origin z u-571+↑(571-p:Nat)=origin z u-↑p by omega,
    show origin z u-571+↑(367:Nat)=origin z u+367-571 by omega] at h
  exact yBitsAt h

theorem removeLast (z : Int) (u : Frame) :
    extraY (remove z u 80) (origin z u+367)=(occupied u,false,false,false,false) := by
  rw [removeBits z u 80 (by decide)]
  cases u <;> decide +kernel

theorem removeFirst (z : Int) (u : Frame) :
    (extraY (remove z u 52) (origin z u+367)).1=false := by
  rw [removeBits z u 52 (by decide)]
  cases u <;> decide +kernel

end Rule30.TrackSpool.Window
