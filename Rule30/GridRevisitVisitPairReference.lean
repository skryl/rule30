import Rule30.GridRevisitVisitPairPeriod

/-!
At each five-cell command field there are two representative phases with opposite first data cells. The other data cell can be chosen independently using the triangular update at the next ray.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace PairRegister

def sampleAt (n a d t : Nat) :=
  Repeat.manyBits (Dispatch.idle t)
    (Repeat.manyBits (stack d) (point (a+128*(n%16))))

def byte (k : Nat) := ((0xc8fa9d05:Nat) >>> (2*(k%16)))%4
def low (k : Nat) := (byte k).testBit 0
def high (k : Nat) := (byte k).testBit 1
def form (k : Nat) := Three.word k ||| (byte k <<< 38)

theorem sampleOk (u j : Nat) (a d t : Nat) (l : t<12) :
    Low (Dispatch.strip (8192*u) (12*(64*a+d)+t+98304*j))
      (sampleAt (u+j) a d t%2^40) := by
  intro r h
  let n := a+128*(u+j)
  have f := fillLocalMany (strip64 n) (stack d)
  rw [add,Repeat.many_ok] at f
  have e := fillLocalMany f (Dispatch.idle t) r h
  rw [Repeat.many_ok] at e
  have v : point n=point (a+128*((u+j)%16)) := by
    have y : sheet n=sheet (a+128*((u+j)%16)) := by unfold sheet n;omega
    have x : idx n=idx (a+128*((u+j)%16)) := by
      apply Fin.ext;unfold idx Dispatch.index n;simp only;omega
    rw [point,point,x,y]
  rw [v] at e
  rw [Dispatch.instant,show (12*(64*a+d)+t+98304*j)%12=t by omega,
    show 8192*u+(12*(64*a+d)+t+98304*j)/12=64*n+d by unfold n;omega,
    Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
  exact e

private theorem table : ∀k : Fin 16,sampleAt k 122 30 8%2^40=form k := by
  decide +kernel

theorem canonical (u j : Nat) :
    Low (Dispatch.strip (8192*u) (94064+98304*j)) (form (u+j)) := by
  have z := sampleOk u j 122 30 8 (by decide)
  have e := table ⟨(u+j)%16,by omega⟩
  have q : form ((u+j)%16)=form (u+j) := by
    unfold form Three.word byte
    rw [Nat.mod_mod,show Three.code ((u+j)%16)=Three.code (u+j) by unfold Three.code;omega]
  change sampleAt ((u+j)%16) 122 30 8%2^40=form ((u+j)%16) at e
  rw [sampleAt,Nat.mod_mod,q] at e
  rw [sampleAt,e] at z
  exact z

theorem loadPins (u j : Nat) :
    Dispatch.strip (8192*u) (94064+98304*j) 38=low (u+j) ∧
    Dispatch.strip (8192*u) (94064+98304*j) 39=high (u+j) := by
  have w := canonical u j
  have f : ∀k : Fin 8,Three.word k<2^38 := by decide +kernel
  have x : Three.word (u+j)<2^38 := by rw [←Three.modWord];exact f ⟨_,by omega⟩
  have y : Three.word (u+j)<2^39 := by omega
  rw [w 38 (by decide),w 39 (by decide),form,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_lt_two_pow x,Nat.testBit_lt_two_pow y,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    Bool.false_or,Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem duplicate (k : Nat) : low (k+8)=(!low k) := by
  have f : ∀i : Fin 16,low (i.val+8)=(!low i) := by decide +kernel
  simpa only [low,byte,Nat.mod_mod,show (k%16+8)%16=(k+8)%16 by omega] using
    f ⟨k%16,by omega⟩

end PairRegister

end Rule30.Grid.Revisit.Visit
