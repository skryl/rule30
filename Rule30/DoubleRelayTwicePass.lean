import Rule30.DoubleRelayTwice

/-! Restoring the four legal pairs of borrows with a five-state device.
Each physical replacement consumes exactly twelve thirteen-tick turns. -/
namespace Rule30.Two.Feedback.Five.Twice
open Control Recurrent

def codes (d : Bool) := head d :: tail d :: (Device.map (decode d)).tape
def load (d : Bool) (y : Row) := Dense.load (codes d) y
def At (x : Row) (d : Bool) (y : Row) (q c : Bool) := Held x (load d y) (flags q c)
def advance (x : Row) := frame x 12
def altered (x : Row) (u : Bool) := frame (after x u) 11

theorem length (d : Bool) : (codes d).length=12 := by
  have e : (Device.map (decode d)).tape.length=10 := Device.cost_map _
  rw [codes,List.length_cons,List.length_cons,e]

theorem valid (d : Bool) : (codes d).all Dense.safe=true := by
  rw [codes,List.all_cons,List.all_cons,(safe _).1,(safe _).2,(Device.map _).safe];rfl

variable {x y : Row} {d q c : Bool}

theorem At.two (v : At x d y q c) :
    read x=d ∧ middle x=(d ^^ q) ∧ front x 19=false ∧ front x 20=c ∧
    closed x=(middle x ^^ c) := by
  have p := openBit (d:=d) (q:=q) (c:=c)
    (y:=Dense.load (tail d::(Device.map (decode d)).tape) y) v
  have t := levels p.2.1
  exact ⟨p.1,t.1,t.2.1,t.2.2,naturalGate p.2.1⟩

theorem At.force (v : At x d y q c) (u : Bool) :
    Ruler.frame (change x u) 1 18=(u ^^ c) ∧
    Held (altered x u) y (flags (q && !d) (c && !u)) := by
  have p := openBit (d:=d) (q:=q) (c:=c)
    (y:=Dense.load (tail d::(Device.map (decode d)).tape) y) v
  have k := relay (d:=d) (q:=q) (c:=c) (y:=Dense.load (Device.map (decode d)).tape y) v u
  have t := (Device.map (decode d)).run k
  have l : (Device.map (decode d)).tape.length=10 := Device.cost_map _
  rw [l,←frame_add,Device.apply_map,(check d q c u).2.2.2.2] at t
  exact ⟨gate p.2.1 u,t⟩

theorem At.next (v : At x d y q c) :
    Held (advance x) y (flags (q && !d) (c && !middle x)) := by
  have h := (v.force (middle x)).2
  rw [altered,actual,←frame_add] at h
  exact h

/-- The altered row is the orbit with just one site changed, in the
absolute coordinates of this pass. The next packet still arrives at
tick 156 at a displacement of minus 72. -/
theorem physicalEdit (x : Row) (u : Bool) (i : Int) :
    altered x u i=run (OutPort.Reuse.put (run x 3) 2 u) 153 (i-72) := by
  have e : change x u=fun j => OutPort.Reuse.put (run x 3) 2 u (j-16) := by
    funext j
    unfold change front Ruler.frame view OutPort.Reuse.put
    dsimp only
    rw [translate,show j+↑(3:Nat)-19=j-16 by omega]
    split <;> split <;> first | rfl | omega
  have h : after x u=fun j => run (OutPort.Reuse.put (run x 3) 2 u) 10 (j-6) := by
    funext j
    rw [after,Ruler.frame,e,translate,show j+↑(10:Nat)-16=j-6 by omega]
  rw [altered,frame,h,translate,←run_add]
  congr 1;omega

theorem physical (x : Row) :
    read x=x (-1) ∧ middle x=run x 3 2 ∧ closed x=run x 4 3 ∧
    ∀ j, advance x j=run x 156 (j-72) := by
  exact ⟨rfl,origin x 3,origin x 4,fun _ => rfl⟩

end Rule30.Two.Feedback.Five.Twice
