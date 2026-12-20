import Rule30.LampStopBorrowToggleContactOctetChainSelect
import Rule30.LampStopBorrowToggleContactOctetCascade

/-!
A single literal at 5 picks the initial phase of the active controller
and is copied to a fresh pair on every update. Nothing else changes in
the initial row. Both exteriors are fixed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
open Packet (Has evolve agree)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6900

def source (d : Bool) : Row := fun i =>
  if i<9 then decide (i=5) && d else Endless.stock i
def first (d : Bool) : Int := if d then 5 else 9
def start (d : Bool) := frame (source d) 157
def visitAt (d : Bool) (k : Nat) := frame (start d) (12288*k)
def initial (d : Bool) : Reg := if d then ⟨4,1,2⟩ else ⟨6,3,1⟩
def atVisit (d : Bool) (k : Nat) := go true true (initial d) k

theorem literal (d e : Bool) : source d 5=d ∧
    ∀i,i≠5 → source d i=source e i := by
  refine ⟨by cases d <;> rfl,?_⟩
  intro i l
  simp only [source,decide_eq_false l,Bool.false_and]

theorem east (d : Bool) (i : Int) (l : 201≤i) :
    source d (i+20)=source d i := by
  simp only [source,Endless.stock,if_neg (show ¬i+20<9 by omega),
    if_neg (show ¬i<9 by omega),if_neg (show ¬i<201 by omega),
    if_neg (show ¬i+20<201 by omega)]
  rw [show (i+20-201).toNat%20=(i-201).toNat%20 by omega]

theorem edge (d : Bool) (t : Nat) :
    frame (source d) t (first d-2*↑t)=true ∧
    ∀i,i<first d-2*↑t → frame (source d) t i=false := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    refine ⟨by cases d <;> decide,?_⟩
    intro i l
    cases d
    · simp only [source,Bool.and_false,if_pos (show i<9 by unfold first at l;omega)]
    · change i<5 at l
      simp only [source,if_pos (show i<9 by omega),
        decide_eq_false (show i≠5 by omega),Bool.false_and]
  | succ t ih =>
    constructor
    · rw [HiddenTile.advance,ih.2 _ (by omega), ih.2 _ (by omega),
        show (first d-2*↑(t+1:Nat)+2:Int)=first d-2*↑t by omega,ih.1]
      rfl
    intro i l
    rw [HiddenTile.advance,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem moving (d : Bool) (t : Nat) :
    frame (source d) t (5-2*↑t)=d ∧ ∀r : Int,r<5-2*↑t → frame (source d) t r=false := by
  cases d
  · exact ⟨(edge false t).2 _ (by rw [show first false=9 by rfl];omega),
      fun r l=>(edge false t).2 _ (by rw [show first false=9 by rfl];omega)⟩
  exact edge true t

theorem fresh (d : Bool) (t : Nat) :
    Cascade.held (frame (source d) t) (Cascade.cut t)=0 ∧
    Cascade.held (frame (source d) (t+1)) (Cascade.cut t)=Cascade.word d false := by
  rw [Cascade.held,Cascade.held,(moving d t).2 _ (by unfold Cascade.cut; omega),
    (moving d t).2 _ (by unfold Cascade.cut; omega),
    show Cascade.cut t-1=5-2*↑(t+1:Nat) by unfold Cascade.cut;omega,
    (moving d _).1,(moving d _).2 _ (by unfold Cascade.cut;omega)]
  exact ⟨rfl,rfl⟩

theorem aligned (d : Bool) : Aligned (start d) (fun _=>false) false false 0 := by
  have agree : ∀i,9≤i → source d i=Endless.board (fun _=>false) false false i := by
    intro i l
    simp only [source,Endless.board,Turn.load,if_neg (show ¬i<9 by omega),
      if_neg (show ¬i<6 by omega),if_neg (show i≠6 by omega),
      if_neg (show i≠7 by omega),if_neg (show i≠8 by omega)]
  intro i l
  exact Ruler.same agree 157 i l

private def raw (d : Bool) := 0x4f3de4f3de4f3de4f3de4f3de4f3de4f3dfcf7f3de4f793cf793de4f78b8f0ee9e0c7a3db14e9c1e2b200+32*d.toNat
private theorem loaded : ∀d,∀i:Fin 323,
    (raw d).testBit i.val=source d (0+↑i.val) := by decide +kernel
private theorem tested : ∀d,
    agree 9 (evolve (raw d) 157) ((initial d).bits true true)=true := by decide +kernel

theorem beginning (d : Bool) : Has (start d) 0 9 ((initial d).bits true true) := by
  have h : Has (source d) 0 323 (raw d) := fun i l=>loaded d ⟨i,l⟩
  exact (Dial.advance (b:=9) h 157 (by decide)).replace (Nat.le_refl _) (tested d)

theorem controller (d : Bool) (k : Nat) :
    Has (visitAt d k) 0 9 ((atVisit d k).bits true true) :=
  ((aligned d).future (beginning d) k).2

theorem phase (k : Nat) : atVisit true k=atVisit false (2+k) := by
  rw [atVisit,atVisit,split]
  have z : go true true (initial false) 2=initial true := by decide +kernel
  rw [z]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
