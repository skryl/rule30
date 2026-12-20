import Rule30.GridRevisitClockRailCounterRestartInput

/-!
All-time terminal detection after the adaptive arithmetic script.
The location of the receiver and its initial closure use command
dimensions alone. The terminal test writes the speed bit on the live
orbit. Both input branches share the whole row except for one site.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
open Cap (Layout close Pulse)

def threshold (v : List Op) (e : Nat) := 33*buffer v+e
def offset (v : List Op) (e : Nat) := length v+203*threshold v e+7847-delay v
def begin (v : List Op) (e : Nat) := delay v+510*threshold v e+17588
def input (v : List Op) (a : Bool) (e : Nat) := close (board (offset v e) v a) 11 (begin v e)

theorem layout (v : List Op) (e : Nat) :
    Layout (offset v e) (length v) (delay v) 11 (begin v e) (threshold v e+36) (threshold v e) := by
  have d : delay v≤120*buffer v := by unfold buffer;omega
  have f := mod15 v
  unfold begin offset threshold
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

variable {v w : List Op} {a b p : Bool} {e : Nat}

theorem alarm (h : Valid v (0,a)) (l : 19≤e) :
    Pulse (input v a e) ↔ result v a=0 := by
  have g := delivers (offset v e) h
  constructor
  · intro t
    by_cases q : result v a=0
    · exact q
    exact False.elim ((layout v e).silent g (Or.inr (by simp [speedBit,bit,q])) t)
  intro t
  rw [show speedBit v a=false by simp [speedBit,bit,t]] at g
  exact (layout v e).early g (by simp only [gain,if_true,threshold];omega)

theorem origin (v : List Op) (a : Bool) (e : Nat) :
    input v a e (↑(offset v e)-2)=a := by
  rw [input,Cap.close,if_neg (by omega),pinSite]

theorem same (v : List Op) (a b : Bool) (e : Nat) (i : Int) (h : i≠↑(offset v e)-2) :
    input v a e i=input v b e i := by simp [input,Cap.close,shared _ v a b i h]

theorem east (v : List Op) (a : Bool) (e : Nat) (i : Int) (h : ↑(offset v e)-2<i) :
    input v a e i=false := by rw [input,Cap.close,if_neg (by omega),board,if_neg (by omega),if_neg (by omega)]

theorem west (v : List Op) (a : Bool) (e : Nat) :
    HiddenTile.Restart.Past (input v a e) (-927-4*↑(begin v e)) := Cap.past _ _ _

def moment (v : List Op) := delay v+1
def site (s : Nat) (v : List Op) := (↑s:Int)+↑(moment v)-22-↑(span v)

theorem on_wire (s : Nat) (h : Valid v (0,a)) (w : List Op)
    (d : w=[] ∨ ∃p u,w=Op.test p::u) (j : Nat) (l : j≤1) :
    Rule30.run (board s (v++w) a) (moment v) (site s v-↑j)=speedBit v a := by
  let r := 2*moment v
  have g := stageAt s h w r
  obtain ⟨t,q⟩ : ∃t,load w (pin Race.tail)=pin t := by
    rcases d with rfl|⟨p,u,rfl⟩
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  rw [q] at g
  obtain ⟨b,c⟩ := contact g.2.1 g.2.2
  have f : steps (steps (snapshot (board s (v++w) a) (s+r)) (delay v)) 1
      (r+22+span v+j)=speedBit v a := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact b
    exact c
  rw [←steps_add,←show moment v=delay v+1 by rfl,view _ _ _ _ (by unfold r;omega),
    show (↑(s+r:Nat)+↑(moment v)-↑(r+22+span v+j:Nat):Int)=site s v-↑j by unfold site;omega] at f
  exact f

theorem spans (v w : List Op) : span (v++w)=span v+span w := by
  induction v with
  | nil => simp [span]
  | cons o v ih =>
    change o.width+span (v++w)=o.width+span v+span w
    rw [ih,Nat.add_assoc]

theorem copies (h : Valid v (0,a)) (w : List Op)
    (d : w=[] ∨ ∃p u,w=Op.test p::u) (e : Nat) (j : Nat) (l : j≤1) :
    Rule30.run (input (v++w) a e) (moment v) (site (offset (v++w) e) v-↑j)=speedBit v a := by
  have f := (layout (v++w) e).room
  rw [length,spans] at f
  rw [input,Cap.front _ (by unfold site;omega)]
  exact on_wire _ h _ d _ l

end Rule30.Grid.Revisit.ClockRail.Machine.Restart
