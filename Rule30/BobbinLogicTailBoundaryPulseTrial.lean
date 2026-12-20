import Rule30.BobbinLogicTailBoundaryPulseLoop

/-! A diagnostic on the countdown machine. At any chosen instruction,
force one intermediate gate cell to a specified bit. With all other
cells unchanged, every later legal instruction and the fixed detector
respond to the newly selected count. The unmodified program is covered
separately by Program.result. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open HiddenTile
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Watch
open Three (western)
open Ruler (frame)
open Register (detector)

theorem later {x : Row} {w m t d : Nat} {b : Bool} (q : d+m=t)
    (e : western (frame x m) w=(!b))
    (g : drop (western (frame x m)) (w+1)=tail true t w) (s : Nat) :
    detector.fires (Rule30.run (Fir.view x (offset t w-↑d)) s) ↔
      s+d=date t w ∧ b=true := by
  let y := Fir.view x (offset t w-↑d)
  have st : Turn.State (Rule30.run y m) (size t) (!b) (gates true t w) := by
    rw [Turn.State,length]
    change Rule30.run y m (port t w)=_ ∧ ∀i,i<port t w → _=_
    constructor
    · rw [show y=Fir.view x (offset t w-↑d) from rfl,Fir.view_run,Fir.view,offset,
        show ↑t-↑w-port t w-↑d+port t w= -↑w+(m:Int) by omega]
      exact e
    intro i l
    have a := congrFun g (port t w-1-i).toNat
    rw [drop,western,frame,tail,show port t w-1-↑(port t w-1-i).toNat=i by omega] at a
    rw [show y=Fir.view x (offset t w-↑d) from rfl,Fir.view_run,Fir.view,offset,
      show ↑t-↑w-port t w-↑d+i= -↑(w+1+(port t w-1-i).toNat:Nat)+(m:Int) by omega]
    exact a
  have v := Turn.across (rs:=[]) (gates true t w) (by rw [List.append_nil];exact st)
  rw [Turn.State,Turn.chain,List.length_nil,Turn.origin,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,truth,length,←run_add,show ((!b) ^^ true)=b by cases b <;> rfl] at v
  rw [show (s+d=date t w)=(s=Turn.report (size t) (m+Turn.duration (count t w))) by
    unfold date Turn.report;apply propext;omega]
  have f := small t w
  apply Turn.alarm _ (by unfold size Turn.duration;omega)
  rw [run_add _ (m+_) 69,←v.1]
  exact Turn.docked v.2

namespace Program
variable {x : Row} {v u : List Loop.Op} {o : Loop.Op} {h k : Nat} {b z : Bool}

theorem combined (u v : List Loop.Op) (s : Tape) :
    code (u++v) s=code u (code v s) ∧
    elapsed (u++v)=elapsed u+elapsed v ∧ span (u++v)=span u+span v := by
  induction u with
  | nil => simp [code,elapsed,span]
  | cons a u ih =>
    rw [List.cons_append,code,code,ih.1,elapsed,elapsed,ih.2.1,span,span,ih.2.2,
      Nat.add_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

def click (u : List Loop.Op) (o : Loop.Op) := elapsed u+(96*o.k+40)
def site (u : List Loop.Op) (o : Loop.Op) (v : List Loop.Op) (k : Nat) :=
  (click u o:Int)-↑(36+span u+30:Nat)-start (u++o::v) k
def edit (h : Nat) (u : List Loop.Op) (o : Loop.Op) (v : List Loop.Op)
    (k : Nat) (b z : Bool) := Register.set
  (Rule30.run (board h (u++o::v) k b) (click u o)) (site u o v k) z

theorem shifted (h : Nat) (u : List Loop.Op) (o : Loop.Op) (v : List Loop.Op)
    (k : Nat) (b z : Bool) :
    edit h u o v k b z=
      Fir.view (force (frame (initial h (u++o::v) k b) (click u o)) (36+span u+30) z)
        (start (u++o::v) k-↑(click u o)) := by
  funext i
  unfold edit board placed site start
  rw [Register.set,Fir.view_run,Fir.view,Fir.view,force,frame]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]
  congr 1
  omega

theorem reach (a : legal h u) (v : List Loop.Op) (o : Loop.Op) (k : Nat) (b : Bool) :
    let r := u++o::v
    Loop.Machine (frame (initial h r k b) (elapsed u)) (36+span u) (value h u)
      (o.slot (code v (ending k b (load true (time r k) (ray r))))) := by
  dsimp only
  apply execute _ a
  rw [←code,←(combined u _ _).1]
  exact Loop.ready _ _

theorem raw (a : legal h u) (l : o.k≤value h u)
    (v : List Loop.Op) (k : Nat) (b : Bool) :
    Rule30.run (board h (u++o::v) k b) (click u o) (site u o v k)=o.test (value h u) := by
  have e := (reach a v o k b).gate l
  rw [←Ruler.add,western,frame] at e
  rw [board,placed,Fir.view_run,Fir.view,site,start]
  unfold click
  rw [show offset (time (u++o::v) k+42) (ray (u++o::v)+60)+
       (↑(elapsed u+(96*o.k+40):Nat)-↑(36+span u+30:Nat)-
         offset (time (u++o::v) k+42) (ray (u++o::v)+60))=
       -↑(36+span u+30:Nat)+(↑(elapsed u+(96*o.k+40):Nat):Int) by omega]
  exact e

theorem trial (a : legal h u) (l : o.k≤value h u)
    (c : legal (o.choose z) v) (e : k≤value (o.choose z) v) (b : Bool) (s : Nat) :
    detector.fires (Rule30.run (edit h u o v k b z) s) ↔
      s+click u o=when (u++o::v) k ∧ output (o.choose z) v k b=true := by
  let r := u++o::v
  let y := force (frame (initial h r k b) (click u o)) (36+span u+30) z
  let delay := 100+Mux.ticks o.lo o.hi
  let lag := delay+(elapsed v+(96*k+140))
  have t : click u o+lag=time r k := by
    unfold click lag time r delay
    rw [(combined u _ empty).2.1,elapsed,Loop.Op.cost]
    omega
  have w : 36+span u+o.size+span v+223=ray r := by
    unfold ray r
    rw [(combined u _ empty).2.2,span]
    omega
  have m := (reach a v o k b).trial l z
  dsimp only at m
  rw [←Ruler.add] at m
  have m' : Loop.Machine (frame y delay) (36+span u+o.size) (o.choose z)
      (code v (ending k b (load true (time r k) (ray r)))) := m
  have g := (last (execute m' c) e).2
  rw [←Ruler.add,←Ruler.add,w] at g
  have u' : Sent (frame y lag) (ray r) (!output (o.choose z) v k b)
      (load true (time r k) (ray r)) := g
  obtain ⟨q,d⟩ := reveal (by unfold ray;omega) u'
  rw [shifted]
  have f := later (t:=time r k+42) (d:=click u o) (m:=lag+42) (x:=y)
    (b:=output (o.choose z) v k b) (w:=ray r+60) (by omega) q d s
  exact f

end Program
end Watch

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
