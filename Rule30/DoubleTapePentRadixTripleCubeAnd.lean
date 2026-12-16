import Rule30.DoubleTapePentRadixTripleCubeFlow

/-! At each productive crossing of the unmodified quiet trajectory,
the command bit H and another naturally high cell J five sites away
are independently writable. The next packet preserves both and
sends their AND into the next productive command. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube.And
open Fir (view)
open Hub (replace)
open Pair (bits)
open Tag (rules Live base)
open Ivy.Bud (check)
open Two.Feedback.Control.Dense (Steps)

def pair (x : Row) (h j : Bool) := replace (changed x h) 4294 j
def word (j : Bool) := if j then 6185919 else 6185903
def label (h j : Bool) := bits h (!j) (!j)

def steps : Bool → Bool → Steps
  | false,false => [(19,"13333"),(19,"33313"),(20,"13333"),(22,"31333"),(23,"13333"),(24,"33331")]
  | false,true => [(19,"13333"),(18,"13333"),(18,"13333"),(17,"13333"),(19,"33331"),(20,"31333")]
  | true,false => [(19,"13333"),(17,"13333"),(14,"13333"),(13,"33331"),(13,"33133"),(13,"13333")]
  | true,true => [(19,"13333"),(22,"33313"),(20,"13333"),(24,"31333"),(24,"13333"),(24,"31333")]

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem verified (h j : Bool) :
    check (width (Opcode.dest (label h j))) (data (Opcode.dest (label h j)))
      (Opcode.key h::Opcode.trail) (steps h j) 25 (word j)=true := by
  decide +revert +kernel

theorem cells (x : Row) (h j : Bool) :
    pair x h j 4289=h ∧ pair x h j 4294=j ∧
      ∀z,z≠4289 → z≠4294 → pair x h j z=run x 60242 z := by
  simp [pair,changed,replace]
  intro z u v
  simp [u,v]

theorem support (x : Row) (h j h' j' : Bool) (z : Int) :
    pair x h j z≠pair x h' j' z ↔ (z=4289 ∧ h≠h') ∨ (z=4294 ∧ j≠j') := by
  by_cases l : z=4289
  · simp [l,(cells _ _ _).1]
  by_cases u : z=4294
  · simp [u,(cells _ _ _).2.1]
  simp [l,u,(cells _ _ _).2.2 z l u]

variable {x : Row}

theorem natural (g : Live x) : pair x true true=run x 60242 := by
  have g0 : Ready x rules 0 0 := g
  have p : Rule30.Packet.Has (view (run x 60242) 4290) 0 25 6185919 := Opcode.Active.word g0.round.one
  have a := (p 4 (by decide)).symm
  rw [view,show (4290:Int)+(0+↑(4:Nat))=4294 by decide] at a
  have b : run x 60242 4289=true := g0.round.scan.one.bit
  funext z
  by_cases l : z=4289
  · rw [l,(cells _ _ _).1,b]
  by_cases u : z=4294
  · rw [u,(cells _ _ _).2.1,a];rfl
  exact (cells _ _ _).2.2 z l u

theorem issued (g : Live x) (h j : Bool) :
    Commands.Issued (pair x h j) 4289 (link (link rest)) h := by
  have a := Tag.Head.issued g h
  refine ⟨(cells _ _ _).1,?_,?_⟩
  · intro i l
    rw [pair,replace,if_neg (by omega)]
    exact a.command _ l
  intro i l
  rw [view,pair,replace,if_neg (by omega)]
  exact a.suffix _ l

theorem high (g : Live x) (h j : Bool) :
    Rule30.Packet.Has (view (pair x h j) 4290) 0 25 (word j) := by
  have a : Rule30.Packet.Has (view (run x 60242) 4290) 0 25 6185919 :=
    Opcode.Active.word (show Ready x rules 0 0 from g).round.one
  have s : ∀v : Bool,∀u : Fin 25,(word v).testBit u.val=
      if u.val=4 then v else Nat.testBit 6185919 u.val := by decide +kernel
  intro i l
  have q := s j ⟨i,l⟩
  dsimp only at q
  rw [q,view,pair,replace,changed,replace,if_neg (show (4290:Int)+(0+↑i)≠4289 by omega)]
  simp only [show (4290:Int)+(0+↑i)=4294 ↔ i=4 by omega]
  split
  · rfl
  exact a i l

theorem entry (g : Live x) (h j : Bool) : Entry (pair x h j) (label h j) := by
  have ok : (Opcode.key h::Opcode.trail).all guard=true := by
    rw [List.all_cons,Opcode.key_safe,Opcode.spins.2]
    rfl
  exact route ok ⟨(issued g h j).suffix,high g h j⟩ (verified h j)

theorem gate (g : Live x) (h j : Bool) :
    Flow (pair x h j) h (!j) (!j) (h ^^ (!j)) (!j) (h && j) := by
  have a := Entry.flow (h:=h) (b:=!j) (c:=!j) (entry g h j) (issued g h j)
  rwa [show ((h ^^ (!j)) && !(!j))=(h && j) by cases h <;> cases j <;> decide] at a

theorem report (g : Live x) (h j : Bool) :
    Outcome (pair x h j) (h ^^ (!j)) (!j) :=
  outcome (Entry.flow (h:=h) (b:=!j) (c:=!j) (entry g h j) (issued g h j))

theorem recovered (g : Live x) (h j : Bool) :
    let y := pair x h j
    (run y 4106 2402 ^^ run y 6147 1460)=h ∧ (!run y 6147 1460)=j ∧
    run y 8188 518=(y 4289 && y 4294) := by
  obtain ⟨u,v,w⟩ := (gate g h j).writes
  dsimp only
  rw [u,v,w,(cells _ _ _).1,(cells _ _ _).2.1]
  simp

theorem revisit (g : Live x) (m : Nat) : Live (orbit x (base m)) := by
  have d : Station.deck (stream rules) (base m)=Station.deck (stream rules) 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have r : Station.Repeats (stream rules) (base m) 3 :=
        ⟨by decide,fun n _ => Tag.repeats.2 n (by omega)⟩
      rw [show base (m+1)=base m+3 by unfold base;omega,r.same,ih]
  change Packet _ (Station.deck (stream rules) 0) 0
  rw [←d]
  exact g.source m

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube.And
