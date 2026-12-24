import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeLast

/-! The link depends only on the source port's spacetime coordinates
and optional distance padding. No source operation is evaluated. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)

def loops (p : Port) (d : Nat) := 14*(d+1+(14+15*p.time+p.pos)/112)+(4*p.time)%14

def gap (p : Port) (d : Nat) : Int := 2*↑p.time-↑p.pos+8*↑(loops p d)

def wallPair (k : Int) (t : Nat) := (wall (10*↑t-k+1),wall (10*↑t-k+2))

def route (p : Port) (d : Nat) : Channel :=
  ⟨p.time+5*loops p d,gap p d,
    fun t => if t<p.time then wallPair (gap p d) t else tailPair (loops p d) (t-p.time),
    by unfold loops;omega⟩

theorem long (p : Port) (d : Nat) :
    14+17*↑p.time+112*↑d≤gap p d := by unfold gap loops;omega

theorem even (p : Port) (d : Nat) : loops p d%2=0 := by unfold loops;omega

theorem beforePort {p : Port} {x : Row} {q : Bool} (h : p.sends x q)
    (d i : Nat) (l : i<p.time) : line x (gap p d) i=wallPair (gap p d) i := by
  have a := long p d
  have g := Port.west h
  rw [line,pair,slice,slice,g.after i _ (by omega),g.after i _ (by omega),
    drift,drift,wallPair]
  congr 2 <;> omega

theorem delivered {p : Port} {x : Row} {q : Bool} (h : p.sends x q)
    (d : Nat) : (route p d).receives x q := by
  constructor
  · intro i l
    change i<p.time+5*loops p d at l
    change line x (gap p d) i=if i<p.time then _ else _
    split
    · exact beforePort h d i (by omega)
    rw [gap,show i=p.time+(i-p.time) by omega,reduceLine]
    rw [Nat.add_sub_cancel_left]
    exact traveling h _ _ (by omega)
  change line x (gap p d) (p.time+5*loops p d)=(q,true)
  rw [gap,reduceLine,contact h,flip,decide_eq_false (by have e := even p d;omega),Bool.xor_false]

theorem Channel.same (c : Channel) (cs : List Cell) (s : Bool) (x : Row)
    (t : Nat) (j : Int) (l : 2*↑t<c.distance+j) :
    ray (c.attach cs s x) t (c.distance+j)=ray x t j := by
  have h : ∀i : Int,0<i → c.attach cs s x i=shift x (-c.distance) i := by
    intro i b
    rw [copy _ _ _ _ _ b,shift,show i-c.distance= -c.distance+i by omega]
  have e := suffix h t (c.distance+j-2*↑t) (by omega)
  rw [east,east,translate,shift,shift,shift,
    show 2*↑t+(c.distance+j-2*↑t)=c.distance+j by omega,
    show -c.distance+(c.distance+j)=j by omega] at e
  exact e

theorem transit {p : Port} {x : Row} {q : Bool} (h : p.sends x q)
    (d : Nat) (cs : List Cell) (s : Bool) (m : Nat) (l : m≤loops p d) :
    let y := (route p d).attach cs s x
    let t := p.time+5*m
    let i : Int := gap p d+↑p.pos+2*↑m
    Rule30.run y t (i+1-↑t)=flip q m ∧ Rule30.run y t (i+2-↑t)=true := by
  have g := (endless h m).2
  let y := (route p d).attach cs s x
  have a (j : Int) (b : 0<j) :
      ray y (p.time+5*m) (gap p d+↑p.pos+2*↑m+j)=Wake.view (p.atRow x) m j := by
    have e := Channel.same (route p d) cs s x (p.time+5*m) (↑p.pos+2*↑m+j)
      (by change 2*↑(p.time+5*m:Nat)<gap p d+_;unfold gap;omega)
    rw [show (route p d).distance+(↑p.pos+2*↑m+j)=gap p d+↑p.pos+2*↑m+j
      by change gap p d+_= _;omega] at e
    rw [show y=(route p d).attach cs s x by rfl,e,Wake.view,Port.atRow,translate,
      ←Carrier.add,shift,shift]
    congr 1
    omega
  exact ⟨(a 1 (by decide)).trans g.1,(a 2 (by decide)).trans g.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
