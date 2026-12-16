import Rule30.ForwardLoomB75StrikeFlight

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rotor.Front.Pair.Compass (stock bit)
open Home.Nine (rhythm)

def site : Int := -881
def quiet (x : Row) := ∀u : Fin 10,run x (700+u.val) site=false
def trace (x : Row) (t : Nat) := ∀u,u<4096 → run x (t+u) site=beat 0 u
def carrier (d p t : Nat) :=
  stock (66+(72-d+t)) (-127+6*↑p-↑(72-d+t:Nat))

def alarm : Detector where
  start := -4976
  pattern := detector.pattern
  nonempty := detector.nonempty

theorem projection (x : Row) : alarm.fires x ↔ detector.fires (view x (-12)) := by
  simp only [Detector.fires,alarm,view]
  constructor
  · intro h i
    rw [show (-12:Int)+(detector.start+↑i.val)= -4976+↑i.val by
      change (-12:Int)+(-4964+↑i.val)=_;omega]
    exact h i
  intro h i
  rw [show (-4976:Int)+↑i.val= -12+(detector.start+↑i.val) by
    change (-4976:Int)+↑i.val= -12+(-4964+↑i.val);omega]
  exact h i

theorem confirms {x : Row} {t : Nat} (h : alarm.fires (run x t)) : trace x t := by
  rw [projection,←Fir.view_run] at h
  intro u l
  have a := confirmed h u l
  rw [Fir.view_run,view] at a
  exact a

theorem periodic (d p t : Nat) : carrier d p t=carrier d p (t+101) := by
  rw [carrier,carrier,stock,stock]
  apply bit.same
  omega

variable {x y : Row} {i : Phase} {k d p : Nat} {post : Code}

theorem Takes.blank (g : Takes x y i k d p post) (b : p≤7) (a : d≤72) : quiet x := by
  intro u
  have c := (sent (y:=Home.cold (arm (depth k) (batch (landing false) (load post y)))) g.2).base
  let r := 700+u.val-d-247
  let j := site+6*↑p+114
  have e : run (frame (dock x d p) 19) r j=run (fun _ => false) r j := by
    apply light_cone
    intro w l f
    unfold j site r at l f
    rw [c _ (by omega),Home.cold,if_neg (by omega)]
  have z (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [z,docked,dock,dock,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view] at e
  rwa [show d+(13*19+r)=700+u.val by unfold r;omega,
    show -6*↑p+(-6*↑(19:Nat)+j)=site by unfold j;omega] at e

theorem Takes.sound (g : Takes x y i k d p post)
    (b : p≤7) (a : d≤72) (e : k≤45) (s : p=7 → d=72)
    (t : Nat) (l : t≤length k-3600) :
    run x (959+t) site=(if p=7 ∧ i=0 ∧ t=486 then false else carrier d p t) := by
  let r := 72-d+t
  let j := (-127:Int)+6*↑p
  have v := (Flight.launching g).free.hears (j:=j) (t:=r)
    (by unfold length at l;unfold rail depth j r;omega) (by unfold j;omega)
  rw [start,dock,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view] at v
  have m : (j= -85 ∧ i=0 ∧ r=486) ↔ (p=7 ∧ i=0 ∧ t=486) := by
    constructor
    · rintro ⟨u,rfl,v⟩
      have h : p=7 := by unfold j at u;omega
      have := s h
      exact ⟨h,rfl,by unfold r at v;omega⟩
    rintro ⟨h,rfl,v⟩
    have := s h
    exact ⟨by unfold j;omega,rfl,by unfold r;omega⟩
  rw [show d+(887+r)=959+t by unfold r;omega,
    show -6*↑p+(-754+j)=site by unfold j site;omega] at v
  simp only [m] at v
  exact v

theorem Takes.emits (g : Takes x y 0 k 72 7 post) : alarm.fires (run x 959) := by
  have q := Flight.launching g
  have a : start (dock x 72 7)=view (run x 959) (-796) := by
    funext j
    rw [start,dock,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [projection,fires]
  intro j l u
  rw [view,show (-12:Int)+(-784+j)= -796+j by omega]
  change view (run x 959) (-796) j=Home.Nine.signal j
  rw [←a,Home.Nine.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail depth;omega)]
  have r := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

end Rule30.ForwardLoom.B75.Strike
