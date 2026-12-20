import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadePin

/-!
A downstream switch driven by the raw fifth trit. Forcing its first cell low at tick four issues a cleared low marker, with no assumptions on subsequent eastern behavior.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade.Tap
open Twin.Stage

def tail := parse "10000"
def plate := true::tail
def mount (s : Tape) := prefixTape plate (reserve 5 s)
def start := digits "2002"
def rest := digits "12201220"

theorem pass : Works (Field.register true) (Field.register true) plate 5 := by
  apply checked (q:=[
    (1,digits "20021220002020122"),(1,digits "200212200020201222"),
    (1,digits "2002020122212122"),(1,digits "2021212122012"),(1,digits "122021221200")])
  decide +kernel

theorem clear : Works bridge (Field.register false) tail 4 := by
  apply checked (q:=[
    (1,digits "20020200"),(1,digits "2021212"),(1,digits "1220"),(0,digits "20021220002020")])
  decide +kernel

private theorem test (a b c : Carry) (s : Trace) :
    examine 18 0x71f84 (a::b::c::s) [cold] (rest++bridge)=true := by
  have e : examine 18 0x71f84 [a,b,c] [cold] (rest++bridge)=true := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact e

variable {x s : Tape} {n i : Nat} {b : Bool}

private theorem begin4 (h : Running x n i b) :
    Future x n start ∧ steps x 4 (n-1)=false ∨ n<2 := by
  by_cases l : 2≤n
  · left
    have f : Future x n (start++[if decide (0<i) || b then warm else cold]) := by
      cases i with
      | zero =>
        have q := h.mark.future
        cases b
        · exact (Live.split (u:=(digits "20020").reverse) (a:=digits "201222") q).1
        exact (Live.split (u:=(digits "20021").reverse) (a:=digits "2200020") q).1
      | succ i =>
        rw [decide_eq_true (by omega : 0<i+1)]
        have q := h.pulses
        rw [Nat.add_comm] at q
        exact (Live.split (u:=(digits "20021").reverse) (a:=digits "2201220") q.split.1.future).1
    obtain ⟨a,q⟩ := Live.split (u:=start.reverse) (a:=[if decide (0<i) || b then warm else cold]) f
    refine ⟨a,?_⟩
    have k := sample q (t:=0) (by simp)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    change state (push (steps x 4)) (2+j)=if decide (0<i) || b then warm else cold at k
    rw [Nat.add_comm,Growth.decode] at k
    rw [show 2+j-1=j+1 by omega]
    unfold Growth.triple at k
    cases o : steps x 4 (j+1) <;> cases p : (decide (0<i) || b) <;> simp [o,p] at k ⊢
  exact Or.inr (by omega)

theorem overwrite (hn : 2≤n) (h : Running x n i b) (d : drop x n=mount s) :
    let y := RingScan.replace (steps x 4) (n-2) false
    Running (steps y 56) (n+96) 0 false ∧ drop (steps y 56) (n+96)=s := by
  let y := RingScan.replace (steps x 4) (n-2) false
  obtain ⟨a,z⟩ := (begin4 h).resolve_right (by omega)
  obtain ⟨w,g⟩ := Stage.unpack (w:=(0xf8ba8 : Nat).testBit) (l:=20)
    (s:=prefixTape tail (reserve 5 s)) d
  have f : Future x (n+20) start := by
    have k : examine 18 0xf8ba8 (trace x n 4) start start=true := by
      rw [past_irrelevant (u:=start) (by decide) _ _ _ []];decide +kernel
    exact examine_ok (l:=18) hn w rfl a k
  have p : Future y n [cold] := by
    apply future_cons.mpr
    refine ⟨?_,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm,Growth.decode]
    rw [show 2+j-1=j+1 by omega] at z
    simp [y,RingScan.replace,show 2+j-2=j by omega,z,Growth.triple]
  have same : drop y n=drop (steps x 4) n := by
    funext j;exact if_neg (by omega : n+j≠n-2)
  have r : Window y n 20 (0x71f84 : Nat).testBit := by
    intro j l
    change drop y n j=_
    rw [same,Repeat.before,show trace (steps x 4) n 4=start.reverse from a,
      fillLocalMany (x:=drop x n) (y:=(0xf8ba8 : Nat).testBit) w _ _ l]
    have e : ∀j : Fin 20,fillTrace start.reverse (0xf8ba8 : Nat).testBit j.val=
        (0x71f84 : Nat).testBit j.val := by decide +kernel
    exact e ⟨j,l⟩
  have m : examine 18 0x71f84 (trace y n 4) [cold] (rest++bridge)=true := by
    rw [trace,trace,trace];exact test _ _ _ _
  have t := examine_ok (l:=18) hn r rfl p m
  obtain ⟨o,q⟩ := Live.split (u:=rest.reverse) (a:=bridge) t
  have l : drop (steps y 8) (n+20)=prefixTape tail (reserve 4 s) := by
    rw [Repeat.before,show trace (steps y 8) (n+20) 8=rest.reverse from o,Rec.split,same,←Rec.split,Repeat.before,
      show trace (steps x 4) (n+20) 4=start.reverse from f,g,←fill_append,
      show rest.reverse++start.reverse=stack 1 by rfl,shiftStock,show 5=4+1 by rfl,Clamp.release]
  obtain ⟨v,c⟩ := packet clear (by omega) ⟨q⟩ l
  have j := Field.endStock l
  rw [show Field.width tail=76 by rfl] at j v c
  change Running (steps y 56) (n+96) 0 false ∧ drop (steps y 56) (n+96)=s
  rw [show 56=8+48 by rfl,steps_add,show n+96=n+20+76 by omega]
  refine ⟨⟨rfl,c⟩,?_⟩
  rw [Repeat.before,show trace (steps (steps y 8) 48) (n+20+76) 48=stack 4 from v,j,reserve,Repeat.packed]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade.Tap

end Rule30.Grid.Revisit.Visit
