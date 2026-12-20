import Rule30.GridRevisitVisitDispatch

/-!
The physical launcher is consumed by the next two binary digits. Its pulse selects hold or increment modulo four on the quotient. The same five-ray strip contains the original two digits and both result bits at fixed relative dates.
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

namespace Dispatch

variable {x : Tape} {a n i k : Nat} {s b d c : Bool}

def path (c : Bool) (j : Nat) := ((Socket.data c).take j).reverse
def raw (s b d c : Bool) (j r : Nat) :=
  (Repeat.manyBits (path c j) (top s b d)).testBit r

theorem Pins.raw (h : Pins x n s b d c) (j r : Nat) (u : j≤13) (l : r<5) :
    steps x j (n+31+r)=Dispatch.raw s b d c j r := by
  have m : (path c j).length=j := by
    rw [path,List.length_reverse,List.length_take,
      show (Socket.data c).length=13 by cases c <;> rfl,Nat.min_eq_left u]
  have g := Live.split (x:=x) (n:=n+31) (u:=path c j) (a:=(Socket.data c).drop j)
    (by rw [path,List.reverse_reverse,List.take_append_drop];exact h.transfer)
  have f : trace (steps x j) (n+31) j=path c j := by
    have e := g.1
    unfold At at e
    rw [m] at e
    exact e
  have w : ∀i<5,drop x (n+31) i=(top s b d).testBit i := h.2.2
  change drop (steps x j) (n+31) r=_
  rw [Repeat.before,f,fillLocalMany w _ _ l,Repeat.many_ok]
  rfl

theorem truth (s b d : Bool) :
    raw s b d s 10 0=(!s) ∧ raw s b d s 10 2=b ∧ raw s b d s 10 3=(b ^^ s) ∧
    raw s b d s 11 2=(!b) ∧ raw s b d s 11 3=(s && b) ∧ raw s b d s 11 4=d ∧
    raw s b d s 12 4=(!(d ^^ (!s && b))) ∧ raw s b d s 13 4=(d ^^ (!s && b)) ∧
    raw s b d (!s) 10 2=b ∧ raw s b d (!s) 11 4=d ∧
    raw s b d (!s) 13 4=(d ^^ (!s && !b)) ∧ raw s b d s 13 0=s := by
  cases s <;> cases b <;> cases d <;> decide +kernel

theorem Pins.read (h : Pins x n s b d s) :
    steps x 10 (n+31)=(!s) ∧ steps x 10 (n+33)=b ∧
    steps x 11 (n+35)=d := by
  obtain ⟨r,t,_,_,_,u,_⟩ := truth s b d
  exact ⟨(h.raw 10 0 (by decide) (by decide)).trans r,
    (h.raw 10 2 (by decide) (by decide)).trans t,
    (h.raw 11 4 (by decide) (by decide)).trans u⟩

theorem Pins.carry (h : Pins x n s b d s) :
    steps x 10 (n+34)=(b ^^ s) ∧ steps x 11 (n+33)=(!b) ∧
    steps x 11 (n+34)=(s && b) ∧
    steps x 12 (n+35)=(!(d ^^ (!s && b))) ∧
    steps x 13 (n+35)=(d ^^ (!s && b)) := by
  obtain ⟨_,_,r,t,u,_,v,z,_⟩ := truth s b d
  exact ⟨(h.raw 10 3 (by decide) (by decide)).trans r,
    (h.raw 11 2 (by decide) (by decide)).trans t,
    (h.raw 11 3 (by decide) (by decide)).trans u,
    (h.raw 12 4 (by decide) (by decide)).trans v,
    (h.raw 13 4 (by decide) (by decide)).trans z⟩

theorem arithmetic (k : Nat) (s : Bool) :
    odd (k+(!s).toNat)=(!(odd k ^^ s)) ∧
    odd ((k+(!s).toNat)/2)=(odd (k/2) ^^ (!s && odd k)) := by
  have e : k%2=0 ∨ k%2=1 := by omega
  have f : k/2%2=0 ∨ k/2%2=1 := by omega
  unfold odd
  cases s <;> rcases e with v|v <;> rcases f with z|z <;> simp [v,z] <;> omega

theorem Pins.selector (h : Pins x n s b d s) : steps x 13 (n+31)=s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w⟩ := truth s b d
  exact (h.raw 13 0 (by decide) (by decide)).trans w

theorem Pins.edited (h : Pins x n s b d s) :
    let y := RingScan.replace x (n+13) (!s)
    steps y 10 (n+33)=b ∧ steps y 11 (n+35)=d ∧
    steps y 13 (n+35)=(d ^^ (!s && !b)) := by
  have f := h.replace (!s)
  obtain ⟨_,_,_,_,_,_,_,_,u,v,w,_⟩ := truth s b d
  exact ⟨(f.raw 10 2 (by decide) (by decide)).trans u,
    (f.raw 11 4 (by decide) (by decide)).trans v,
    (f.raw 13 4 (by decide) (by decide)).trans w⟩

end Dispatch

end Rule30.Grid.Revisit.Visit
