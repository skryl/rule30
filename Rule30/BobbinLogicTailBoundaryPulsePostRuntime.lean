import Rule30.BobbinLogicTailBoundaryPulsePostTrip

/-! The same intervention site works at any beat on a single
infinite clock, as well as all positive beats on a running countdown.
The intervention describes a separate diagnostic trajectory. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Probe
variable {x : Row} {m k : Nat}

private theorem combine (u v : List Bool) :
    Field.width (u++v)=Field.width u+Field.width v ∧
    ∀s : Tape,prefixTape (u++v) s=prefixTape u (prefixTape v s) := by
  induction u with
  | nil => simp [Field.width,prefixTape]
  | cons b u ih =>
    rw [List.cons_append,Field.width,Field.width,ih.1,Nat.add_assoc]
    exact ⟨rfl,fun _ => by rw [prefixTape,prefixTape,ih.2]⟩

private theorem block (j : Nat) :
    ∃p,Field.width p=56+632*j ∧ front=prefixTape p stock := by
  induction j with
  | zero => exact ⟨[false,false,false,false],rfl,rfl⟩
  | succ j ih =>
    obtain ⟨p,l,e⟩ := ih
    refine ⟨p++program,?_,?_⟩
    · rw [(combine _ _).1,l,span];omega
    rw [(combine _ _).2,←copies,e]

private theorem firstSeven (p : List Bool)
    (d : front=prefixTape p stock) (l : 2≤Field.width p) :
    Shows (Toggle.board front) (Field.width p) (stack 7).reverse := by
  obtain ⟨a,u⟩ := Field.Machine.Fixed.start 3 false front
  have f := a.pulses
  rw [show 3*3=7+2 by rfl] at f
  have g := f.split.1
  have t : drop (steps (Machine.Fixed.supply 3 false front) (12*7)) (16+56*3)=prefixTape p (fillTrace (stack 7) stock) := by
    rw [Repeat.before,show trace _ _ _=_ from g,u,d]
    exact shiftStock _ _ _
  have y := installed front
  exact Toggle.expose (r:=Field.width p) y.1 a.pulses (u.trans y.2.symm)
    (Distance.future (Field.across g t)) l (by decide)

theorem ready (k : Nat) : primed (Rule30.run forever (start k)) := by
  obtain ⟨p,w,e⟩ := block (3*k)
  rw [show 56+632*(3*k)=56+start k by unfold start;omega] at w
  have u := firstSeven p e (by omega)
  rw [w] at u
  have d : frame forever (start k)=forever := by
    have a (j : Nat) : frame forever (12*j)=forever := by
      induction j with
      | zero => exact Ruler.origin _
      | succ j hh =>
        rw [show 12*(j+1)=12*j+12 by omega,clock,hh]
    rw [show start k=12*(158*k) by unfold start;omega]
    exact a _
  have q : Rule30.run forever (start k)=
      HiddenTile.Fir.view (Toggle.board front) (-20-↑(start k)) := by
    funext i
    have z := congrFun d (i-↑(start k))
    rw [Ruler.frame,Int.sub_add_cancel] at z
    rw [z,forever,HiddenTile.Fir.view,HiddenTile.Fir.view]
    congr 1;omega
  rw [q]
  refine ⟨?_,?_⟩
  · intro t l
    rw [←u t l,trit,trit,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,
      HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,
      show -20-↑(start k)+(2-↑(36:Nat)+↑t)=2-↑(56+start k:Nat)+↑t by omega,
      show -20-↑(start k)+(1-↑(36:Nat)+↑t)=1-↑(56+start k:Nat)+↑t by omega]
  · funext j
    rw [drop,western,HiddenTile.Fir.view,Toggle.board,if_neg (by omega),
      show (-(-20-↑(start k)+ -↑(36+j:Nat):Int)).toNat=Field.width p+j by omega,
      e,Field.late]

theorem during (h : Echo.At x 36 (14*m)) (l : k<m) :
    primed (Rule30.run x (start k)) := by
  have a := walk h (Nat.le_of_lt l)
  have z := Meet.take a.stored
  rw [show 4*(14*(m-k))=(4*(14*(m-k))-7)+7 by omega,stack,
    append_train,List.reverse_append] at z
  have q : Shows (frame x (start k)) (36+start k) (stack 7).reverse := Meet.take z
  refine ⟨?_,?_⟩
  · intro t lt
    rw [←q t lt,trit,trit,←Ruler.add,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,
      ←run_add,show (2-↑(36:Nat)+↑t:Int)=2-↑(36+start k:Nat)+↑(start k+t:Nat) by omega,
      show (1-↑(36:Nat)+↑t:Int)=1-↑(36+start k:Nat)+↑(start k+t:Nat) by omega]
  · funext j
    rw [←congrFun a.tape j,drop,drop,western,western,Ruler.frame,
      show -↑(36+start k+j:Nat)+↑(start k)= -↑(36+j:Nat) by omega]

end Probe
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
