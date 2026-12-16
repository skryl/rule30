import Rule30.ForwardLoomRunnelInflate

/-! Parse each input independently. A group beginning with a zero
has one digit. A group beginning with a three has the public width.
All digits enter the same literal stream of physical commands. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (tree)

def chunks (d : Nat) : Word → List Word
  | [] => []
  | false::w => [false]::chunks d w
  | true::w => (true::w.take (width d-1))::chunks d (w.drop (width d-1))
termination_by w => w.length
decreasing_by all_goals simp <;> omega

def count (d : Nat) (w : Word) := (chunks d w).length
def raw (d : Nat) (w : Word) (k : Nat) := ((chunks d w)[k]?).getD [false]
def panel (d : Nat) (w : Word) := symbols w++List.replicate (width d-w.length) Key.idle
def stationAt (d : Nat) (w : Word) (k : Nat) := panel d (raw d w k)

theorem front (d : Nat) : ∃w,piece d true=true::w := by
  induction d with
  | zero => exact ⟨[],rfl⟩
  | succ d ih =>
    obtain ⟨w,e⟩ := ih
    rw [node,initialPart,e]
    simp only [List.cons_append]
    exact ⟨_,rfl⟩

theorem split (d : Nat) (b : Bool) (w : Word) :
    chunks d (piece d b++w)=piece d b::chunks d w := by
  cases b
  · rw [low,List.cons_append,List.nil_append,chunks]
  obtain ⟨v,e⟩ := front d
  have h : width d-1=v.length := by rw [width,e,List.length_cons,Nat.add_sub_cancel]
  rw [e,List.cons_append,chunks,h,List.take_left,List.drop_left]

theorem parsed (d : Nat) (w : Word) : chunks d (inflate d w)=w.map (piece d) := by
  induction w with
  | nil => rw [empty,chunks,List.map_nil]
  | cons b w ih => rw [emit,split,ih,List.map_cons]

theorem retained (d : Nat) (w : Word) : (chunks d (inflate d w)).flatten=inflate d w := by
  induction w with
  | nil => rw [empty,chunks,List.flatten_nil]
  | cons b w ih => rw [emit,split,List.flatten_cons,ih]

theorem sizeAt (d i : Nat) : count d (tree (i+d))=(tree i).length := by
  rw [count,treeLaw,parsed,List.length_map]

theorem indexed (d i k : Nat) :
    raw d (tree (i+d)) k=piece d (Plait.label (i+1) k) := by
  rw [raw,treeLaw,parsed,List.getElem?_map,Plait.label,Plait.labels]
  cases (tree i)[k]?
  · exact (low _).symm
  rfl

theorem sizePiece (d : Nat) (b : Bool) : (piece d b).length≤width d := by
  cases b
  · rw [low,List.length_cons,List.length_nil]
    exact nonempty _
  exact Nat.le_refl _

theorem widthAt (d i k : Nat) : (stationAt d (tree (i+d)) k).length=width d := by
  rw [stationAt,indexed,panel,List.length_append,symbols,List.length_map,List.length_replicate]
  have := sizePiece d (Plait.label (i+1) k)
  omega

theorem action (d : Nat) (w : Word) (i : Phase) :
    execute (panel d w) i=execute (symbols w) i := by
  rw [panel,append,idle]

theorem effective (d i k : Nat) (p : Phase) :
    execute (stationAt d (tree (i+d)) k) p=move (digit (Plait.label (i+1) k)) p := by
  rw [stationAt,indexed,action,letter]

end Rule30.ForwardLoom.Runnel
