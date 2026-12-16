import Rule30.ForwardLoomRunnelContact

/-! Every intermediate substitution layer has physical boundaries.
The two successive values of site 7 differ exactly for a generated
three. Concatenating such readings recovers every one-position FIFO
of an equal input up to the full chosen depth. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo (read stamp State)
open Bobbin.Fifo.Depth (tree digits)
open Plait (intact)

def stream (x : Row) : List Word → Word
  | [] => []
  | w::ws =>
    let y := run x (time (symbols w))
    (x 7 ^^ y 7)::stream y ws

def interval (side : Bool) (x : Row) (d k : Nat) := if side then right x d k else base x d k
def letters (x : Row) (d r k : Nat) (side : Bool) (w : Word) :=
  stream (interval side x d k) (chunks r (raw d w k))

def layer (x : Row) (d r : Nat) (side : Bool) (w : Word) :=
  (List.ofFn fun k : Fin (count d w) => letters x d r k.val side w).flatten

def sourceAt (a b r : Nat) := read (Plait.tape a b) (stamp (Plait.tape a b) r)

variable {x : Row} {p : Phase} {v : Script} {i j d r s n k : Nat} {b : Bool}

theorem Ready.series {w : Word} (g : Ready x (symbols (inflate r w)++v) p) (l : p≠6) :
    stream x (chunks r (inflate r w))=w := by
  induction w generalizing x p with
  | nil => rw [empty,chunks,stream]
  | cons b w ih =>
    rw [emit,split,stream]
    rw [emit,symbolsAppend,List.append_assoc] at g
    rw [g.flips l,ih g.command (pulse b p l).1]

theorem Held.readBack (g : Held x d b p) (l : p≠6) (a : d=s+r) :
    stream x (chunks r (piece d b))=piece s b := by
  obtain ⟨w,h⟩ := g
  have u : piece d b=inflate r (piece s b) := by rw [a,Nat.add_comm,piece,compose];rfl
  rw [panel,List.append_assoc,u] at h
  rw [u]
  exact h.series l

theorem Loaded.layerAt (g : Loaded x d i j n) (a : d=s+r) (u : k<n)
    (l : intact (i+1) (j+1) k=true) :
    letters x d r k false (tree (i+d))=piece s (Plait.label (i+1) k) ∧
    letters x d r k true (tree (j+d))=piece s (Plait.label (j+1) k) := by
  rw [letters,letters,indexed,indexed,interval,interval,if_neg (by decide),if_pos rfl]
  have e (z : Bool) : saved z≠6 := by cases z <;> decide
  exact ⟨(g.left u l).readBack (by decide) a,(g.right u l).readBack (e _) a⟩

theorem Loaded.column (g : Loaded x d i i n) (a : d=s+r)
    (u : (tree i).length≤n) (side : Bool) :
    layer x d r side (tree (i+d))=tree (i+s) := by
  have e (k : Nat) (l : k<(tree i).length) :
      letters x d r k side (tree (i+d))=piece s (Plait.label (i+1) k) := by
    have p := g.layerAt a (show k<n by omega) (Plait.equal _ _)
    cases side
    · exact p.1
    exact p.2
  rw [layer,treeLaw i s,←retained s (tree i)]
  congr 1
  rw [parsed]
  apply List.ext_getElem (by rw [List.length_ofFn,List.length_map,sizeAt])
  intro k h l
  rw [List.length_map] at l
  rw [List.getElem_ofFn,List.getElem_map,e k l,Plait.label,Plait.labels,List.getElem?_eq_getElem l]
  rfl

theorem sourceLayer (a : d=s+r) :
    sourceAt (i+d) (j+d) r=Bobbin.Fifo.Depth.pair (i+s) (j+s) := by
  rw [sourceAt,Bobbin.Fifo.exact,Plait.scanned,a,←Nat.add_assoc,←Nat.add_assoc,
    Bobbin.Fifo.Depth.peelMany]

theorem Loaded.allLayers (g : Loaded x d i i n) (a : d=s+r)
    (u : (tree i).length≤n) :
    let w := tree (i+d)
    sourceAt (i+d) (i+d) r=State.mk 0
      (digits (layer x d r false w)++digits (layer x d r true w)) := by
  dsimp only
  rw [sourceLayer a,g.column a u,g.column a u]
  rfl

end Rule30.ForwardLoom.Runnel
