import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkFeed
import Rule30.LampStopEchoRepeat

/-!
A fixed detector for the two-input gate. One branch keeps supplying Q forever. On the other branch the same clock carries a selected unbounded count before the release.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Three (western)

variable {y : Row} {w : Nat} {o : Op}

theorem control (e : 2≤w) (h : Supply y w) (d : drop (western y) w=o.slot stock) :
    (o.test=false → Stop.Dormant y (w+o.rays)) ∧
    (o.test=true → Stop.Armed y (w+o.rays) (o.depth 0)) := by
  have z : drop (western y) (w+o.rays)=stock := by rw [Rec.split,d,o.endStock]
  exact ⟨fun a => ⟨by omega,quiet e h d a,z⟩,fun a => ⟨by omega,loud e h d a,z⟩⟩

def Op.port (o : Op) := Stop.place (36+o.rays)
def Op.date (o : Op) := Stop.start (o.depth 0)
def align (o : Op) := HiddenTile.Fir.view (ready o) o.port

theorem sampled (o : Op) (t : Nat) :
    Stop.Fires (Rule30.run (align o) t) 0 ↔ Stop.Fires (Rule30.run (ready o) t) o.port := by
  unfold Stop.Fires Ruler.frame align
  simp only [HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero,Int.zero_add,Int.add_assoc]

theorem trigger (o : Op) :
    (o.test=false → ∀t, ¬Stop.Fires (Rule30.run (align o) t) 0) ∧
    (o.test=true →
      (∀t, t<o.date → ¬Stop.Fires (Rule30.run (align o) t) 0) ∧
      (∃t,o.date+1440≤t ∧ t≤o.date+2887 ∧ Stop.Fires (Rule30.run (align o) t) 0) ∧
      (∀k, ∃t,k≤t ∧ Stop.Fires (Rule30.run (align o) t) 0)) := by
  obtain ⟨d,a⟩ := control (o:=o) (by decide : 2≤36) (supply 36 _) (wires 36 _)
  constructor
  · intro b t f
    exact Stop.quiet (d b) o.port (by unfold Op.port Stop.place;omega) t ((sampled o t).mp f)
  intro b
  refine ⟨fun t l f => Stop.absent (a b) l (by unfold Op.port Stop.place;omega)
    ((sampled o t).mp f),?_,?_⟩
  · obtain ⟨t,l,r,f⟩ := Stop.window (a b)
    exact ⟨t,l,r,(sampled o t).mpr f⟩
  intro k
  obtain ⟨t,l,f⟩ := Stop.often (a b) o.port k
  exact ⟨t,l,(sampled o t).mpr f⟩

theorem detected (o : Op) :
    (∃t,Stop.Fires (Rule30.run (align o) t) 0) ↔ (o.u || !o.v)=true := by
  constructor
  · rintro ⟨t,f⟩
    change o.test=true
    cases b : o.test with
    | false => exact False.elim ((trigger o).1 b t f)
    | true => rfl
  intro b
  obtain ⟨t,_,f⟩ := ((trigger o).2 b).2.2 0
  exact ⟨t,f⟩

theorem raw (o : Op) :
    align o (↑o.rays+753)=o.u ∧ align o (↑o.rays+751)=o.v ∧
    Rule30.run (align o) 6 (↑o.rays+749)=o.test := by
  unfold align
  rw [HiddenTile.Fir.view_run]
  simp only [HiddenTile.Fir.view]
  rw [show o.port+(↑o.rays+753)= -42 by unfold Op.port Stop.place;omega,
    show o.port+(↑o.rays+751)= -44 by unfold Op.port Stop.place;omega,
    show o.port+(↑o.rays+749)= -46 by unfold Op.port Stop.place;omega]
  exact literal o

theorem left (o : Op) (k : Nat) : align o (759-↑k)=stock k := by
  have z : drop (western (ready o)) (36+o.rays)=stock := by
    rw [Rec.split,ready,wires,o.endStock]
  change ready o (o.port+(759-↑k))=_
  rw [show o.port+(759-↑k)= -↑(36+o.rays+k:Nat) by unfold Op.port Stop.place;omega]
  exact congrFun z k

theorem right (o : Op) (p : Int) (l : ↑o.rays+759<p) :
    align o p=Three.wind 4 (p-775) := by
  have a : (36: Int)+(o.port+p)=p-759-↑o.rays := by unfold Op.port Stop.place;omega
  change board (o.slot stock) ((36:Int)+(o.port+p))=_
  rw [a,(Toggle.installed _).1 _ (by omega)]
  unfold Three.wind Three.phaseBit
  have sz := o.size.2
  rw [show (p-759-↑o.rays-1).toNat%20=(p-775-1).toNat%20 by omega]

private theorem onTape (o : Op) (p : Int) (l : p≤ -36) :
    ready o p=input 0 o stock p := by
  let i := (-p-36).toNat
  rw [show p= -↑(36+i:Nat) by unfold i;omega]
  exact (congrFun (wires 36 (o.slot stock)) i).trans
    (congrFun (Loop.ready 0 (o.slot stock)).payload i).symm

theorem separate (u v a b : Bool) (m k : Nat) (p : Int)
    (l : p≠ ↑(Op.rays ⟨u,v,m,k⟩)+753)
    (r : p≠ ↑(Op.rays ⟨u,v,m,k⟩)+751) :
    align ⟨u,v,m,k⟩ p=align ⟨a,b,m,k⟩ p := by
  by_cases z : ↑(Op.rays ⟨u,v,m,k⟩)+759<p
  · rw [right _ _ z,right ⟨a,b,m,k⟩ p z]
  let q := Op.port ⟨u,v,m,k⟩+p
  have d : q≤ -36 := by unfold q Op.port Stop.place;omega
  change ready ⟨u,v,m,k⟩ q=ready ⟨a,b,m,k⟩ q
  rw [onTape _ _ d,onTape _ _ d]
  apply independent <;> unfold q Op.port Stop.place <;> omega

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
