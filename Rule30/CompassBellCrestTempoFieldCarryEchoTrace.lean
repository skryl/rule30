import Rule30.CompassBellCrestTempoFieldCarryEcho

/-! Outside the primer and the three data ticks, every raw reading is universal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Routing.Op (LeftEq)
open Fir (view)

variable {m q : Menu} {i j k t : Nat} {x y : Row}

theorem primer (h : Choral.Loaded m i x) (l : t<1100) :
    run x (7514+t) Oak.station=(Lilt.history (m i)).testBit t := by
  let z : Row := fun p => if p=0 then true else x p
  have p : Choral.Loaded m i z := fun r g => by
    rw [show z r=if r=0 then true else x r by rfl,if_neg (by omega),h r g]
  have e : run x (7514+t) Oak.station=run z (7514+t) Oak.station := by
    apply light_cone
    intro r _ b
    exact (if_neg (by unfold Oak.station at b;omega : ¬r=0)).symm
  rw [e]
  exact Lilt.samples p.covered rfl l

theorem stage (h : Choral.Loaded m i x) (g : Choral.Loaded q j y) (l : t<570) :
    run x (8614+t) Oak.station=run y (8614+t) Oak.station := by
  have s := Lilt.common (Lilt.stage h.covered).1 (Lilt.stage g.covered).1 l
  rw [Lilt.port,Lilt.port,depart,depart,Fir.view_run,Fir.view_run,Fir.view_run,Fir.view_run,
    view,view,←run_add,←run_add,←run_add,←run_add] at s
  rwa [←Nat.add_assoc] at s

def hazard (t : Nat) := (7830≤t ∧ t<8604) ∨ Recur.gap t

theorem stable (h : Choral.Loaded m i x) (g : Choral.Loaded q j y)
    (l : t<period+10) (r : ¬hazard t) :
    run x t Oak.station=run y t Oak.station := by
  unfold hazard at r
  by_cases a : t<period
  · by_cases u : t<7830
    · exact early h g u
    by_cases z : t<8614
    · let k := t-7514
      have p : 1090≤k ∧ k<1100 := by unfold k;omega
      rw [show t=7514+k by unfold k;omega,primer h p.2,primer g p.2,
        Lilt.finish _ p.1 p.2,Lilt.finish (q j) p.1 p.2]
    by_cases s : t<9184
    · rw [show t=8614+(t-8614) by omega]
      exact stage h g (by omega)
    exact Classical.byContradiction (fun d =>
      r (Or.inr ((late h g (by omega) a).mp d).1))
  rw [show t=period+(t-period) by omega,run_add,run_add]
  exact early h.next.1 g.next.1 (by omega)

theorem excludes (h : Choral.Loaded m i x) (l : 7820≤t) (r : t<8604) :
    ¬Lilt.hears (run x) (t+10) := by
  intro p
  apply Lilt.excludes (m i) (t-7514) (by omega) (by omega)
  intro j u
  rw [←primer h (by omega),show 7514+(t-7514+j)=t+10-10+j by omega]
  exact p j u

theorem limit (b : Bool) : ∀i : Fin 14,
    ¬∀j : Fin 11,Oak.wave b (35+i.val+j.val)=Lilt.key.testBit j.val := by
  cases b <;> decide +kernel

theorem beyond (h : Choral.Loaded m i x) (l : 9218<t) (r : t≤9232) :
    ¬Lilt.hears (run x) (t+10) := by
  intro p
  let s : Fin 14 := ⟨t-9219,by omega⟩
  apply limit (Recur.result (x 0) (m i)) s
  intro j
  have g := h.transmit.wave (t:=35+s.val+j.val) (by omega)
  rw [Recur.out,Fir.view_run,view,←run_add,show 9184+(35+s.val+j.val)=t+10-10+j.val by
    unfold s;simp;omega] at g
  exact g.symm.trans (p _ j.isLt)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
