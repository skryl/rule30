import Rule30.GridRevisitVisitPairController

/-!
Attach an arbitrary western operand behind the command and two independent data cells. Each physical return preserves the interface, including all of the transformed western operand.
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

namespace PairRegister
open Ruler (frame)
variable {x : Row} {k : Nat} {v : Data}

def attach (k : Nat) (v : Data) (s : Tape) : Row := fun z =>
  if z= -38 then v.1 else if z= -39 then v.2 else if z≤ -40 then s (-z-40).toNat
  else Three.compact k z

def contents (x : Row) : Tape := fun i => x (-40-↑i)

theorem loaded (k : Nat) (v : Data) (s : Tape) : State (attach k v s) k v := by
  constructor
  · constructor
    · intro z l
      rw [attach,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact (Three.prepared k).east _ l
    intro r l
    rw [Three.western,attach,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact (Three.prepared k).cells _ l
  rfl

theorem readBack (k : Nat) (v : Data) (s : Tape) : contents (attach k v s)=s := by
  funext i
  rw [contents,attach,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (-(-40-↑i:Int)-40).toNat=i by omega]

theorem State.rebuild (h : State x k v) : x=attach k v (contents x) := by
  funext z
  rw [attach]
  split
  · rename_i e
    rw [e]
    exact congrArg Prod.fst h.data
  split
  · rename_i e
    rw [e]
    exact congrArg Prod.snd h.data
  split
  · rw [contents,show (-40-↑(-z-40).toNat:Int)=z by omega]
  by_cases a : 0<z
  · exact (h.clock.east z a).trans ((Three.prepared k).east z a).symm
  have e := (h.clock.cells (-z).toNat (by omega)).trans
    ((Three.prepared k).cells (-z).toNat (by omega)).symm
  rwa [Three.western,Three.western,show (-↑(-z).toNat:Int)=z by omega] at e

def update (k : Nat) (v : Data) (s : Tape) : Tape :=
  contents (frame (attach k v s) 98304)

theorem advance (k : Nat) (v : Data) (s : Tape) :
    frame (attach k v s) 98304=attach (k+1) (act k v) (update k v s) :=
  (loaded k v s).next.rebuild

theorem State.drive (h : State x k v) :
    contents (frame x 1) 0=(contents x 0 ^^ (v.1 || v.2)) := by
  have b : x (-38)=v.1 := congrArg Prod.fst h.data
  have c : x (-39)=v.2 := congrArg Prod.snd h.data
  rw [contents,Three.drift x 0,Ruler.origin]
  change (x (-40) ^^ (x (-39) || x (-38)))=_
  rw [c,b,Bool.or_comm]
  rfl

theorem actPeriod (k : Nat) (v : Data) (i : Nat) :
    runData (k%8) v i=runData k v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [runData,runData,ih]
    unfold act
    rw [show (k%8+i)%8=(k+i)%8 by omega]

theorem orbit (k : Nat) (v : Data) : runData k v 16=v := by
  have f : ∀k : Fin 8, ∀b c : Bool, runData k (b,c) 16=(b,c) := by decide +kernel
  rw [←actPeriod]
  exact f ⟨k%8,by omega⟩ v.1 v.2

theorem State.same (h : State x k v) : State (frame x 1572864) k v := by
  have z := h.cycles 16
  rw [orbit] at z
  refine ⟨⟨z.clock.east,?_⟩,z.data⟩
  change Three.Block38 _ (Three.word k)
  rw [←Three.modWord,show (k+16)%8=k%8 by omega |>.symm,Three.modWord]
  exact z.clock.cells

end PairRegister

end Rule30.Grid.Revisit.Visit
