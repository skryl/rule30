import Rule30.WatchHeadEquityGate

/-!
A second and third diagnostic change the size of the increment at
equality. One changes a late written operand. The other changes
the control cell on the subsequent gain card. Both yield a complete
new pending state, with the same V and the same remaining commands.
-/
namespace Rule30.HeadEquity
open Ruler (frame add same)
open Quad.Glider
open Quad.Glider.Tally (Machine Pending Bank rest)
open HeadRates (shift)

def adjusted (s : State) (d : Nat) : State := ⟨s.v+d,s.v,s.r+1⟩

def fork (x : Row) (s : State) (t : Nat) (k : Int) (b : Bool) :=
  run (Courier.set (run x t) (k+↑s.time+↑t) b) (3818-t)

variable {x : Row} {n r d t : Nat} {p : Tape} {s : State} {k : Int} {b : Bool}

theorem shiftSet (x : Row) (s : State) (t : Nat) (k : Int) (b : Bool) :
    Courier.set (frame (shift x s.time) t) k b=
    shift (Courier.set (run x t) (k+↑s.time+↑t) b) (↑s.time+↑t) := by
  funext i
  rw [cross]
  simp only [shift,Courier.set,show i+(↑s.time+↑t)=k+↑s.time+↑t ↔ i=k by omega]

theorem Engine.amend (h : Engine x n p s) (dt : t≤3818) (lo : k<0) (small : d≤2)
    (a : Pending (frame (Courier.set (frame (shift x s.time) t) k b) (3818-t))
      (edge (s.r+1)) d (cards p (s.r+1))) :
    Engine (fork x s t k b) n p (adjusted s d) := by
  let y := Courier.set (frame (shift x s.time) t) k b
  have g : shift (fork x s t k b) (adjusted s d).time=frame y (3818-t) := by
    unfold y
    rw [shiftSet,cross,show (↑s.time:Int)+↑t+↑(3818-t:Nat)=↑(adjusted s d).time by
      simp only [adjusted,State.time];omega]
    rfl
  have l : (adjusted s d).Valid n := by
    have := h.valid.index
    refine ⟨by simp [adjusted],by simp [adjusted];omega,Or.inl ?_⟩
    simp [adjusted,State.gap];omega
  refine ⟨l,?_,?_⟩
  · have e : ∀ i≥0,y i=frame (shift x s.time) t i := by
      intro i hi
      simp [y,Courier.set,show i≠k by omega]
    rw [g]
    intro i hi
    have m := same e (3818-t) i hi
    rw [←add,show t+(3818-t)=3818 by omega] at m
    exact m.trans (h.high.returned _ (by decide) _ hi)
  rw [Low,g,show (adjusted s d).gap=d by simp [adjusted,State.gap];omega]
  exact a

theorem active (h : Low x s p) (eq : s.u=s.v) :
    Machine x (edge s.r) false (cards p s.r) := by
  have g : Pending x (edge s.r) s.gap (cards p s.r) := h
  have a := g.ready
  rwa [show s.gap=0 by unfold State.gap;omega,Nat.mul_zero,Ruler.origin] at a

theorem inhibit (h : Machine x (edge r) false (cards p r)) (m : p r=(false,false)) :
    let y := frame x 1955
    y (edge r-2581)=true ∧
    Pending (frame (Courier.set y (edge r-2581) false) 1863)
      (edge (r+1)) 1 (cards p (r+1)) := by
  have f : cards p r 0=.probe false false := by rw [(first p r).1,m]
  have l := h.step.ready
  rw [f] at l
  change Machine (frame x 1955) (edge r-2524) true (rest (cards p r) 1) at l
  obtain ⟨a,_,z⟩ := l.suppress (first p r).2
  have b := l.bank.tail
  rw [show edge r-2524-57=edge r-2581 by omega] at a z
  rw [Tally.rest_add,show 1+1=2 by decide,later,
    show edge r-2524-2524=edge (r+1) by unfold edge;omega] at z b
  have g : Courier.Below (Courier.set (frame x 1955) (edge r-2581) false)
      (frame x 1955) (edge (r+1)) := by
    intro i hi
    rw [Courier.set,if_neg (by unfold edge at *;omega)]
  exact ⟨a,remaining z (b.keep g) (by decide) (by decide) (by decide)⟩

theorem Engine.suppress (h : Engine x n p s) (eq : s.u=s.v) (m : p s.r=(false,false)) :
    let k := edge s.r-2581
    frame (shift x s.time) 1955 k=true ∧
    (s.next p).u=s.u+2 ∧
    Engine (fork x s 1955 k false) n p (adjusted s 1) := by
  have a := inhibit (active h.low eq) m
  exact ⟨a.1,by rw [(State.equal p eq).1,m];rfl,
    h.amend (by decide) (by unfold edge;omega) (by decide) a.2⟩

end Rule30.HeadEquity
