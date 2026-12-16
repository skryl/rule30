import Rule30.ForwardLoomBraidIntake

/-! The whole left half-line is shared for every opcode and operand.
The center of the moving packet starts at 111 and reaches 101 in
12 ticks. Only the bit at 109 varies through that site at arrival. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Watched.Control

def landing (w : Word) := Rejoin.control routePlan (tape (script w))
def west (w : Word) := Rejoin.control launchPlan (landing w)
def spanOf (w : Word) := 2387+310*(w.length+1)
def seed (f : Key) (a b : Bool) (w : Word) := Watched.Control.build (west w) (start f a b)
def code (f : Key) (a b : Bool) := FeedRail.encoding (fun _ => 0) spanOf west (fun _ => start f a b)
def Prepared (X : Row) (f : Key) (a b : Bool) (w : Word) := LeftOf X (seed f a b w) 119
def Ready (Y : Row) (d : Bool) (w : Word) :=
  LeftOf Y (Watched.Control.build (landing w) (panel d)) 109
def Joined (Z : Row) (d : Bool) (w : Word) := LeftOf Z (machine w (arrived d)) 13

theorem fixedWest (w : Word) : Rejoin.Wall (west w) (spanOf w) := by
  have h : Rejoin.Wall (tape (script w)) (span (script w)) :=
    fixed _ (by rw [Rejoin.size];omega)
  have e := h.extend (by rw [span,Rejoin.size];omega) routePlan
  have v := e.extend (by rw [routeSize];omega) launchPlan
  rw [routeSize,launchSize,span,Rejoin.size] at v
  rw [spanOf,show 2387+310*(w.length+1)=31*6+(31*71+31*(20*(w.length+1)/2)) by omega]
  exact v

theorem installed (f : Key) (a b : Bool) (w : Word) : Prepared ((code f a b).row w) f a b w := by
  have e := FeedRail.encoded (fun _ => 0) spanOf west (fun _ => start f a b) w (fixedWest _)
  intro j _
  rw [code,e,FeedRail.shift]
  change seed f a b w (j-0)=seed f a b w j
  rw [Int.sub_zero]

theorem restrict {X : Row} {p : Rail} {x y n m : Nat}
    (h : LeftOf X (Watched.Control.build p x) m) (l : n≤m) (e : x%2^n=y) :
    LeftOf X (Watched.Control.build p y) n := by
  subst y
  intro i u
  rw [h _ (by omega)]
  by_cases g : i≤0
  · rw [Watched.Control.build,Watched.Control.build,if_pos g,if_pos g]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [right,right]
  exact Watched.initial _ _ _ (by omega)

variable {X Y : Row} {f : Key} {a b d : Bool} {w : Word}

theorem Prepared.start (h : Prepared X f a b w) :
    Ready (run X 12) (evaluate f a b) w ∧ ∀j,j<6 → beat X j=true := by
  obtain ⟨g,l,r⟩ := startOK f a b
  obtain ⟨z,q⟩ := watch (w:=launchPlan) (n:=119) (p:=landing w) h g (by omega)
  rw [launchSize] at z q
  exact ⟨restrict z l r,q⟩

theorem Ready.physical (h : Ready Y d w) : Y 109=d := by
  rw [h _ (by decide),show (109:Int)=1+↑(108:Nat) by decide,right]
  exact (edit d).2

theorem Ready.change (h : Ready Y d w) : Ready (Recall.reverseAt Y 108) (!d) w := by
  rw [Ready,←(edit d).1,←Recall.change]
  intro i e
  rw [Recall.reverseAt,Recall.reverseAt,h i e]

theorem Ready.endAt (h : Ready Y d w) :
    Joined (run Y 142) d w ∧ ∀j,j<71 → beat Y j=true := by
  obtain ⟨g,l,_⟩ := routeOK d
  obtain ⟨z,q⟩ := watch (w:=routePlan) (n:=109) (p:=tape (script w)) h g (by omega)
  rw [routeSize] at z q
  exact ⟨fun i r => z i (by omega),q⟩

theorem Prepared.joined (h : Prepared X f a b w) :
    Joined (run X 154) (evaluate f a b) w ∧ ∀j,j<77 → beat X j=true := by
  obtain ⟨v,g⟩ := h.start
  obtain ⟨z,t⟩ := v.endAt
  rw [show (154:Nat)=12+142 by rfl,run_add]
  refine ⟨z,?_⟩
  intro j u
  by_cases e : j<6
  · exact g j e
  rw [beat,show 2*j+1=12+(2*(j-6)+1) by omega,run_add]
  exact t _ (by omega)

end Rule30.ForwardLoom.Braid.Intake
