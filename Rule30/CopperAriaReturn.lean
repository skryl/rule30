import Rule30.CopperAriaRun

/-! At a genuine singleton return the raw head itself is the sender input, exactly at the launch tick and at the actual rank. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Refrain (slack instant)
def singleton := Weave.input [false]

theorem weight (j : Nat) : age j singleton=517*2^j := by
  rw [Nat.mul_comm];rfl

private theorem four (c : Clock) (j n : Nat) (g : 1≤j) (z : Refrain.pin c 1=false)
    (a : c.E+n=517*2^j) (h : c.row (n+4*2^j) (c.tap (j+1))=true) :
    slack c j=4*2^j := by
  have k : Refrain.straight c j=false := Bool.eq_false_iff.mpr fun r =>
    Bool.false_ne_true (z.symm.trans ((Refrain.consecutive c j).mp r 1 g))
  rw [show 4*2^j=2^(j+1)*2 by rw [Nat.pow_succ];omega,c.stride,decide_eq_false
    (by decide : ¬(2:Nat)%2=1),Bool.xor_false] at h
  have p := Refrain.origin c (j:=j) (n:=n) (b:=true)
    (w:=[false,false,false,false,false,false,false]) (a.trans (weight j).symm)
  have r : Refrain.pin c j=true := by
    cases f : Refrain.pin c j
    · rw [f,h] at p
      contradiction
    rfl
  rw [slack,Refrain.units,r,k,Nat.pow_succ]
  simp
  omega

variable (q : Socket) (d : Nat) (u : Word)

theorem returnTime (g : 1≤q.command) (a : d%8=4)
    (ct : run (install q d u) q.tick (Chant.port q)=true)
    (e : q.elapsed+age 0 u=521*2^q.command)
    (f : age 0 u≤2^q.command)
    (w : (state q.prog u q.command).tape=singleton) :
    launch q d u q.command=q.tick := by
  have z := pin q d u q.elapsed
  rw [show q.period*q.elapsed=q.tick from rfl,placed,ct] at z
  let n := 517*2^q.command-age 0 u
  have r : age 0 u+n=517*2^q.command := by unfold n;omega
  have s : q.elapsed=n+4*2^q.command := by omega
  rw [s] at z
  have l := four _ _ _ g (inverted q d u a g) r z.symm
  rw [launch,instant,Queue.Binary.elapsed,w,weight,l]
  exact congrArg (q.period*·) s.symm

theorem direct (k : launch q d u q.command=q.tick) :
    site q d u q.command=Chant.port q := by
  rw [site,k,placed]

end Rule30.Copper.Aria
