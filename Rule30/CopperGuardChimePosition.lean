import Rule30.CopperGuardChimeRepeat

/-!
A spatial reference supplies a threshold. Move the clock's initial
frame right by the reference drift, leaving the station at sites 0,1.
No subtraction or comparison of ages is used to select a branch.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open ForwardLoom.Echo (reading western)
open Plan.Packed (pack pack_bit pack_lt)

def scale (p : Program) := period p*2^30
def distance (p : Program) (n : Nat) := scale p*n
def install (p : Program) (a r : Nat) :=
  slide (view p (2^30*a)) (-↑(distance p r))

def heard (x : Row) (t : Nat) := reading x 0 t≠reading x 0 (t+11)

variable (p : Program) (a r : Nat)

theorem large : width≤scale p :=
  Nat.le_trans (by decide : width≤2^30) (Nat.le_mul_of_pos_left _ (baseClock p).positive)

theorem speed : 0<scale p := Nat.mul_pos (baseClock p).positive (Nat.two_pow_pos _)

theorem window (t : Nat) (i : Int) :
    run (install p a r) t i=run (stock p) (distance p a+t) (i+↑(distance p a)-↑(distance p r)) := by
  have e : view p (2^30*a)=slide (run (stock p) (distance p a)) (distance p a) := by
    rw [distance,scale,Nat.mul_assoc]
    rfl
  rw [install,e,slideRun,slide,slideRun,slide,run_add]
  congr 1
  omega

theorem pair (t : Nat) :
    reading (install p a r) 0 t=
      reading (stock p) (↑(distance p a)-↑(distance p r)) (distance p a+t) := by
  rw [reading,reading,window,window]
  congr 2 <;> omega

theorem held (l : a≤r) (t : Nat) : ¬heard (install p a r) t := by
  have y : distance p a≤distance p r := Nat.mul_le_mul_left _ l
  obtain ⟨g,b⟩ := clean p
  have c (i : Int) (u : i≤1) : run (install p a r) t i=run (install p a r) (t+11) i := by
    rw [window,window,(g.protected b _).1 _ (by change _<6;omega),
        (g.protected b _).1 _ (by change _<6;omega)]
    exact same (by omega)
  exact fun f => f (Prod.ext (c 0 (by omega)) (c 1 (by omega)))

theorem recurrent (h : r<a) (v : Nat) :
    ∃ t, v≤t ∧ t≤v+distance p (a-r)+width+10 ∧ heard (install p a r) t := by
  let j := distance p (a-r)
  have e : j+distance p r=distance p a := by
    rw [show j=distance p (a-r) by rfl,distance,distance,distance,←Nat.mul_add,
        Nat.sub_add_cancel (by omega)]
  have s : width≤j := Nat.le_trans (large p) (Nat.le_mul_of_pos_right _ (by omega : 0<a-r))
  let u := 10-(distance p a+v+10)%11
  have l : u≤10 := by unfold u;omega
  have d : (distance p a+(v+u))%11=0 := by unfold u;omega
  obtain ⟨i,b,g⟩ := forced p d j s
  refine ⟨v+u+i,by omega,by omega,?_⟩
  rw [heard,pair,pair,show (↑(distance p a):Int)-↑(distance p r)=↑j by omega,
    show distance p a+(v+u+i)=distance p a+(v+u)+i by omega,
    show distance p a+(v+u+i+11)=distance p a+(v+u)+i+11 by omega]
  exact g

theorem restart (v : Nat) : (∃t, v≤t ∧ heard (install p a r) t) ↔ r<a := by
  constructor
  · rintro ⟨t,_,e⟩
    exact Nat.lt_of_not_ge (fun l => held p a r l t e)
  intro h
  obtain ⟨t,x,_,b⟩ := recurrent p a r h v
  exact ⟨t,x,b⟩

end Rule30.Copper.GuardChime
