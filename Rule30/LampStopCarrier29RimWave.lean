import Rule30.LampStopCarrier29RimEdge

/-! A common period-16994 strip. The active marker passes every section, toggling forever at 223-tick intervals. -/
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def odd (k : Nat) := decide (k%2=1)
def digit (b : Bool) : Carry := if b then warm else hot

structure ArrivalAt (x : Row) (n p t : Nat) (b : Bool) : Prop where
  aligned : (p+t)%58=0
  prior : ∀r<t,trit x n r=mode (p+r)
  observed : trit x n t=digit b

def Wave (x : Row) (n p t : Nat) (b : Bool) :=
  ∀k : Nat, ArrivalAt x (n+293*k) (p+9*k) (t+223*k) (b ^^ odd k)

variable {x : Row} {n p t : Nat} {v : Trace} {b : Bool}

theorem Edge.read (e : Edge x n p t v) (l : 0<v.length)
    (d : v[0]=digit b) : ArrivalAt x n p t b := by
  refine ⟨e.aligned,e.prior,?_⟩
  have g := e.emit 0 l
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at g
  exact g.trans d

theorem ArrivalAt.raw (e : ArrivalAt x n p t b) :
    frame x t (1-↑n)=(!b) ∧ trit x n t≠mode (p+t) := by
  have f := e.observed
  rw [Quad.Pulse.Beat.Toggle.trit] at f
  rw [e.observed,mode_congr (p:=0) e.aligned]
  cases b
  · exact ⟨(show ∀u v : Bool,triple u v=hot → v=true by decide) _ _ f,by decide +kernel⟩
  exact ⟨(show ∀u v : Bool,triple u v=warm → v=false by decide) _ _ f,by decide +kernel⟩

theorem even (e : Edge x n p t (burst false)) (l : 2≤n) (s : Stock x n p) :
    Wave x n p t false := by
  intro k
  have h := repeatA e l s (k/2)
  by_cases u : k%2=1
  · have d := s.drop (2*(k/2))
    rw [show n+293*(2*(k/2))=n+586*(k/2) by omega,show p+9*(2*(k/2))=p+18*(k/2) by omega] at d
    have z := h.a (by omega) d.first
    rw [show n+293*k=n+586*(k/2)+293 by omega,show p+9*k=p+18*(k/2)+9 by omega,
        show t+223*k=t+446*(k/2)+223 by omega,odd,decide_eq_true u]
    exact z.read (by decide +kernel) rfl
  rw [show n+293*k=n+586*(k/2) by omega,show p+9*k=p+18*(k/2) by omega,
      show t+223*k=t+446*(k/2) by omega,odd,decide_eq_false u]
  exact h.read (by decide +kernel) rfl

theorem follow (e : Edge x n p t (burst b)) (l : 2≤n) (s : Stock x n p) :
    Wave x n p t b := by
  cases b
  · exact even e l s
  have h := even (e.b l s.first) (by omega) (s.drop 1)
  intro k
  cases k with
  | zero =>
    rw [show n+293*0=n by omega,show p+9*0=p by omega,show t+223*0=t by omega]
    exact e.read (by decide +kernel) rfl
  | succ k =>
    have a : (true ^^ odd (k+1))=(false ^^ odd k) := by
      by_cases v : k%2=1
      · simp [odd,v,show (k+1)%2=0 by omega]
      simp [odd,v,show (k+1)%2=1 by omega]
    rw [show n+293*(k+1)=n+293+293*k by omega,show p+9*(k+1)=p+9+9*k by omega,
      show t+223*(k+1)=t+223+223*k by omega,a]
    exact h k

theorem Stock.relay (s : Stock x n p) (h : ∀r<t,trit x n r=mode (p+r)) (j : Nat) :
    ∀r<t,trit x (n+293*j) r=mode (p+9*j+r) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [show n+293*(j+1)=n+293*j+293 by omega,show p+9*(j+1)=p+9*j+9 by omega]
    exact (s j).broadcast ih

theorem Stock.until (s : Stock x n p) (h : ∀r<t,trit x n r=mode (p+r)) :
    Stock (frame x t) n (p+t) := by
  intro j
  rw [show p+t+9*j=p+9*j+t by omega]
  exact (s j).quiet (s.relay h j)

theorem Stock.period (s : Stock x n p) (i : Int) (l : i≤ -↑n) :
    x (i-16994)=x i := by
  let j := (-i-↑n).toNat
  have e : i= -↑(n+293*(j/293)+j%293:Nat) := by unfold j;omega
  rw [e,show (-↑(n+293*(j/293)+j%293:Nat)-16994:Int)=
    -↑(n+293*(j/293+58)+j%293:Nat) by omega,
    s (j/293+58) _ (by change j%293<293;omega),s (j/293) _ (by change j%293<293;omega),
    Plate.word,Plate.word,show (p+9*(j/293+58))%58=(p+9*(j/293))%58 by omega]

end Rule30.LampStop.Carrier29.Rim
