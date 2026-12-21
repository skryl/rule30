import Rule30.LampStopCarrier29RimQuarterDuetBridgeRingsTrace

/-! A shifted Q aperture. The same finite check covers
every duration of a quiet input. It yields both the current raw strip
and the entire output prehistory, including incomplete periods. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings

open Rearm (carrier)

def phaseAt (w p t : Nat) := advance (carrier p t) w

structure Pass (w m p q : Nat) : Prop where
  width : 2≤m
  reset : phaseAt w p 29%2^m=w
  read : ∀i : Fin 29,tip (phaseAt w p i.val) m=Carrier29.clock (q+i.val)

def Before (x : Row) (n p t : Nat) := ∀i<t,trit x n i=Carrier29.clock (p+i)

variable {x : Row} {n m p q t i j w z : Nat}

theorem Before.short (a : Before x n p t) (h : i≤t) : Before x n p i :=
  fun _ l => a _ (by omega)

theorem Before.seen (a : Before x n p t) : Shows x n (carrier p t) := by
  intro i l
  simp only [carrier,List.length_map,List.length_range] at l
  simp only [carrier,List.getElem_map,List.getElem_range]
  exact a _ l

theorem Before.later (a : Before x n p t) (l : 29*i+j≤t) :
    Shows (frame x (29*i)) n (carrier p j) := by
  intro r f
  simp only [carrier,List.length_map,List.length_range] at f
  simp only [carrier,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (a _ (by omega)).trans (clock_congr (by omega))

theorem Strip.residue (a : Strip x n m w) (e : w%2^m=z) : Strip x n m z := by
  intro i l
  rw [←e,Nat.testBit_mod_two_pow]
  simpa [l] using a i l

theorem Pass.still (s : Pass w m p q) (g : Strip x n m w) (a : Before x n p t) :
    Strip (frame x t) n m (phaseAt w p (t%29)) := by
  have size : ∀k,(carrier p k).length=k := by simp [carrier]
  have f : Strip (frame x (29*(t/29))) n m w := by
    rw [show 29*(t/29)=(carrier p 29).length*(t/29) by rw [size]]
    apply g.repeat (v:=carrier p 29)
    · intro r
      have h := s.reset
      conv => rhs; rw [←h,Nat.testBit_mod_two_pow]
      simp [r.isLt,phaseAt]
    intro j l
    rw [size]
    exact a.later (by omega)
  have y := f.apply (a.later (i:=t/29) (j:=t%29) (by omega))
  rw [←Ruler.add,size,show 29*(t/29)+t%29=t by omega] at y
  exact y

theorem Pass.carries (s : Pass w m p q) (g : Strip x n m w) (a : Before x n p t) :
    Before x (n+m) q t := by
  intro i l
  have y := (s.still g (a.short (Nat.le_of_lt l))).out s.width
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at y
  exact y.trans ((s.read ⟨i%29,by omega⟩).trans (clock_congr (by simp)))

theorem Pass.silent (s : Pass w m p q) (g : Strip x n m w) (a : Quiet x n p) :
    Quiet x (n+m) q := by
  intro i
  exact s.carries g (t:=i+1) (fun r _ => a r) i (by omega)

theorem Pass.ready (s : Pass w m p q) (g : Strip x n m w) (a : Before x n p t)
    (e : phaseAt w p (t%29)%2^m=z) : Strip (frame x t) n m z :=
  (s.still g a).residue e

theorem Strip.together (a : Strip x n m w) (b : Strip x (n+m) m w) :
    Strip x n (m+m) ((w%2^m) ||| (w<<<m)) := by
  intro i l
  rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases q : i<m
  · simp [q,show ¬(m≤i) by omega,a i q]
  have h : m≤i := by omega
  have u : i-m<m := by omega
  simp [q,h]
  change x (-↑(n+i:Nat))=_
  rw [show n+i=n+m+(i-m) by omega]
  exact b _ u

end Adjust.Quarter.Duet.Bridge.Rings
end Rule30.LampStop.Carrier29.Rim
