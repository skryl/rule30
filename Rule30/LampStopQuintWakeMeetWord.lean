import Rule30.LampStopQuintWakeMeetProgram

/-!
Read just the final low bit when the other incoming bit is high.
The two histories for 185 ticks at the station first differ on tick
182. The positive history ends an eleven-bit word at that tick.
The negative one can switch to a permanent high at tick 184.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open HiddenTile.Restart (Past Bar)

def stamp (c : Bool) := if c then 0x4890dbc075c11b89ff24b8a0a8e488a40100f3ab98e6d9
    else 0x10890dbc075c11b89ff24b8a0a8e488a40100f3ab98e6d9
def trace (c : Bool) (t : Nat) := (stamp c).testBit t
def word : Nat := 0x489
def hit (f : Nat → Bool) (t : Nat) := ∀j : Fin 11, f (t+j.val)=word.testBit j.val
def rings (x : Row) := ∃t,hit (fun u => run x u 0) t

private theorem early (c : Bool) : ∀u : Fin 90,
    (layer (western (mark true c) 2) u.val).testBit (120-u.val)=trace c u.val := by
  cases c <;> decide +kernel

private theorem late (c : Bool) : ∀u : Fin 95,
    (layer (western (mark true (!c)) 2) u.val).testBit (150-u.val)=trace c (90+u.val) := by
  cases c <;> decide +kernel

theorem listen (h : Pair x 0 true c) (l : t≤184) : run x t 0=trace c t := by
  have a : ∀d,132≤span true d := by decide +kernel
  by_cases z : t<90
  · have e := (Patch.cover h 2).2
    have v := e.read (t:=t) (d:=120) (by omega) (by have := a c;omega)
    rw [show (0:Int)-60*↑(2:Nat)+↑(120:Nat)=0 by decide] at v
    exact v.trans (early c ⟨t,z⟩)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  have e := (Patch.cover h.step 2).2
  have v := e.read (t:=u) (d:=150) (by omega) (by have := a (!c);omega)
  rw [show (0:Int)-30-60*↑(2:Nat)+↑(150:Nat)=0 by decide,←run_add] at v
  exact v.trans (late c ⟨u,by omega⟩)

def wave (t : Nat) :=
  if t<12 then Beat.normal t else if t≤196 then trace false (t-12) else true

theorem on : hit (trace true) 172 := by unfold hit;decide +kernel

theorem still (t : Nat) : ¬hit Beat.normal t := by
  have z : ∀u : Fin 12, ¬∀i : Fin 11,Beat.normal (u.val+i.val)=word.testBit i.val := by
    decide +kernel
  intro h
  apply z ⟨t%12,by omega⟩
  intro i
  dsimp only
  rw [Beat.normal,show (t%12+i.val)%12=(t+i.val)%12 by omega]
  exact h i

theorem never (t : Nat) : ¬hit wave t := by
  have q : ∀u : Fin 197,¬∀i : Fin 11,wave (u.val+i.val)=word.testBit i.val := by
    decide +kernel
  intro h
  by_cases l : t<197
  · exact q ⟨t,l⟩ h
  have g := h ⟨1,by decide⟩
  dsimp only at g
  rw [wave,if_neg (by omega),if_neg (by omega)] at g
  exact (by decide : true≠word.testBit 1) g

end Rule30.LampStop.Quint.Wake.Meet.Filter
