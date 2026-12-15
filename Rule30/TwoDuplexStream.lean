import Rule30.TwoDuplexPacked

/-!
An arbitrary finite two-state transducer on top of a suffix of
other instructions. The terminal cell and guard enable another
transducer or a register bank. The output tape is a sequence of
raw observations, with no access to the initial program.
-/
namespace Rule30.Two.Duplex
open Ruler

def runGates (b : Bool) : List Gate → List Bool × Bool
  | [] => ([],b)
  | g::gs =>
    let z := runGates (g.next b) gs
    (g.emit b::z.1,z.2)

def observe (x : Row) (j : Int) : Nat → List Bool
  | 0 => []
  | k+1 => report x j :: observe (frame x 8) (j-16) k

theorem samples (x : Row) (j : Int) (n : Nat) :
    observe x j n = (List.range n).map fun i => run x (8*(i+1)) (j-8*(i+1:Int)+4) := by
  induction n generalizing x j with
  | zero => rfl
  | succ n ih =>
    rw [observe,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · rw [report,frame];congr 1;omega
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp]
    conv => rhs;rw [show 8*(i+1+1)=8+8*(i+1) by omega]
    have e := congrFun (add x 8 (8*(i+1))) (j-16-16*(i+1:Int)+4)
    unfold frame at e
    rw [show j-16-16*(i+1:Int)+4+↑(8*(i+1):Nat)=j-16-8*(i+1:Int)+4 by omega,
      show j-16-16*(i+1:Int)+4+↑(8+8*(i+1):Nat)=j-8*(↑(i+1:Nat)+1)+4 by omega] at e
    exact e.symm

variable {x : Row} {j : Int} {ws : List Nat} {gs : List Gate}

theorem stream (h : Ready x j (gs.map Gate.word ++ ws)) (u : x (j+1)=true) :
    let z := runGates (x j) gs
    let y := atTime x gs.length
    let i := pos j gs.length
    observe x j gs.length=z.1 ∧ y i=z.2 ∧ Ready y i ws ∧ y (i+1)=true := by
  induction gs generalizing x j with
  | nil => simpa [runGates,atTime,pos,observe,Ruler.origin] using And.intro h u
  | cons g gs ih =>
    obtain ⟨a,r⟩ := Ready.gate (g:=g) (ws:=gs.map Gate.word ++ ws) h u
    obtain ⟨d,b,f⟩ := a.run
    obtain ⟨v,z,t⟩ := ih r (by rwa [show j-16+1=j-15 by omega])
    rw [b] at v z
    dsimp only [atTime,pos,List.length_cons]
    rw [show 8*(gs.length+1)=8+8*gs.length by omega,add,
        show j-16*↑(gs.length+1:Nat)=j-16-16*gs.length by omega]
    refine ⟨?_,z,t⟩
    rw [observe,report,d,v,runGates]

theorem execute (gs : List Gate) (j : Int) (b : Bool) :
    let x := seed j (gs.map Gate.word) b
    (observe x j gs.length,run x (8*gs.length) (j-8*gs.length))=runGates b gs := by
  obtain ⟨h,u,q⟩ := seed.ready j (gs.map Gate.word) b
  obtain ⟨a,c,_⟩ := stream (gs:=gs) (ws:=[]) (by rwa [List.append_nil]) u
  rw [q] at a c
  rw [atTime,pos,frame,show j-16*gs.length+↑(8*gs.length:Nat)=j-8*gs.length by omega] at c
  dsimp only
  rw [a,c]

end Rule30.Two.Duplex
