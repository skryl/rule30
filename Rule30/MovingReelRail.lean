import Rule30.MovingReelPort

/-! A programmed return path. Each contact consumes one literal
control cell immediately west of the traveling three cells. -/
namespace Rule30.MovingReel
open CyclicScan
open Routing.Op (LeftEq Pins preserve readied)
open ForwardLoom.Braid (view view_run)

def railTape : List Bool → Row → Row
  | [],y => y
  | b::p,y => (railPort b).load (railTape p y)

def atRail (p : List Bool) : Int := 6*↑p.length
def coming (p : List Bool) (s : Register) := p.foldl readPort s

def Inbound (x y : Row) (p : List Bool) (s : Register) :=
  LeftEq (view x (atRail p)) (railTape p y) ∧ s.placed (view x (atRail p)) ∧ s.ok=true

variable {p q : List Bool} {x y z : Row} {s r : Register} {a b : Bool} {n : Nat}

theorem railTape.same (p : List Bool) (l : Pins x n y) :
    Pins (railTape p x) (16*p.length+n) (railTape p y) := by
  induction p with
  | nil => simpa only [railTape,List.length_nil,Nat.mul_zero,Nat.zero_add] using l
  | cons b p ih =>
    rw [railTape,railTape,List.length_cons,show 16*(p.length+1)+n=(railPort b).width+(16*p.length+n)
        by change 16*(p.length+1)+n=16+(16*p.length+n);omega]
    exact preserve (railPort.safe b) ih

theorem Inbound.read (g : Inbound x y (b::p) s) :
    x (atRail (b::p)-1)=(!b) := by
  have q := (readied (y:=railTape p y) (railPort.safe b) g.1).1 15 (by change 15<16;decide)
  rw [view,show (-(↑(railPort b).width):Int)+↑(15:Nat)= -1 by rfl] at q
  rw [show atRail (b::p)-1=atRail (b::p)+ -1 by omega,←q]
  cases b <;> decide

theorem Inbound.step (g : Inbound x y (b::p) s) : Inbound (run x 10) y p (readPort s b) := by
  have u := railPort.go (y:=railTape p y) (b:=b) g.2.1 g.2.2 g.1
  have e : Twin.after (view x (atRail (b::p))) 10 (-6)=view (run x 10) (atRail p) := by
    funext i
    rw [Twin.after,view_run,view,view,view]
    congr 1
    unfold atRail
    rw [List.length_cons]
    omega
  rw [e] at u
  exact ⟨u.1,u.2,readPort.ok g.2.2 _⟩

def reroute (x : Row) (p : List Bool) (a : Bool) : Row :=
  fun i => if i=atRail p-1 then !a else x i

theorem Inbound.switch (g : Inbound x y (b::p) s) (a : Bool) :
    Inbound (reroute x (b::p) a) y (a::p) s := by
  let j := atRail (b::p)
  have e : view (reroute x (b::p) a) (atRail (a::p))=swapSite (view x j) a := by
    funext i
    change (if j+i=j-1 then !a else x (j+i))=(if i= -1 then !a else x (j+i))
    simp only [show j+i=j-1 ↔ i= -1 by omega]
  rw [Inbound,e]
  refine ⟨LeftEq.trans ?_ (railPort.same b a (railTape p y)),?_,g.2.2⟩
  · intro i l
    rw [swapSite,swapSite,g.1 _ l,railTape]
  intro i u
  rw [swapSite,if_neg (by omega)]
  exact g.2.1 _ u

theorem Inbound.along (q : List Bool) (g : Inbound x y (q++p) s) :
    Inbound (run x (10*q.length)) y p (coming q s) := by
  induction q generalizing x s with
  | nil => exact g
  | cons b q ih =>
    rw [List.length_cons,show 10*(q.length+1)=10+10*q.length by omega,run_add]
    exact ih g.step

theorem Inbound.endpoints (g : Inbound x y p s) :
    LeftEq (run x (10*p.length)) y ∧ (coming p s).placed (run x (10*p.length)) := by
  have q := Inbound.along (p:=[]) p (by rw [List.append_nil];exact g : Inbound x y (p++[]) s)
  rw [Inbound,railTape,show view (run x (10*p.length)) (atRail [])=run x (10*p.length)
    by funext i;rw [view,show atRail []=0 by rfl,Int.zero_add]] at q
  exact ⟨q.1,q.2.1⟩

theorem Inbound.quiet (g : Inbound x z p s) (h : Inbound y z p r) (u : n≤10*p.length) :
    run x n (-948)=run y n (-948) := by
  induction p generalizing x y n s r with
  | nil =>
    rw [List.length_nil,Nat.mul_zero] at u
    rw [show n=0 by omega,run,run]
    exact (g.1.trans h.1.symm) (-948) (by decide)
  | cons b p ih =>
    rw [List.length_cons] at u
    by_cases q : n<10
    · apply light_cone
      intro i _ l
      have a := (g.1.trans h.1.symm) (i-atRail (b::p)) (by unfold atRail;omega)
      rwa [view,view,show atRail (b::p)+(i-atRail (b::p))=i by omega] at a
    rw [show n=10+(n-10) by omega,run_add,run_add y]
    exact ih g.step h.step (by omega)

end Rule30.MovingReel
