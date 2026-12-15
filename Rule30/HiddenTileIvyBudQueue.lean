import Rule30.HiddenTileIvyBudMark

/-! Each dormant hold of the first pass corresponds to one
source zero. The hidden bit says whether a second generated
symbol remains at the back. After the first pass it controls
the next physical writer at a fixed site on every turn. -/
namespace Rule30.HiddenTile.Ivy.Bud.Block
open Willow (Slot)
open Twig (Raw Strike)

def Loaded (x : Row) (n : Nat) (a b : Bool) := Ready x (4*n) (Willow.pair a b)
def queued (r : Nat → Row) (n u : Nat) :=
  pending (4*n-u) (bit r (4*n) 0 u)

variable {x : Row} {n k t u d j : Nat} {a b : Bool}

theorem Loaded.writes (g : Loaded x n a b) :
    Raw (aperture x (4*n) 0) a ∧ child x (4*n) 0=a ∧
    queue n a b 2=zeros (4*n)++waiting (child x (4*n) 0) b := by
  have e : child x (4*n) 0=a := (Ready.child g _).trans (Willow.pair.left a b)
  rw [e]
  exact ⟨by have z := Ready.raw g 0;rw [state,if_pos rfl,Willow.pair.left] at z;exact z,
    rfl,writtenPair _ _ _⟩

theorem Loaded.bitAt (g : Loaded x n a b) (k : Nat) (l : u≤4*n) :
    bit (run x) (4*n) k u=(a && b) := by
  have e := (Ready.memory g k l).hidden
  rw [state] at e
  split at e
  · rw [product,Willow.pair.left,Willow.pair.right] at e
    exact e
  rw [next,product.recovered,product,Willow.pair.left,Willow.pair.right] at e
  exact e

theorem Loaded.pending (g : Loaded x n a b) (h : (a || b)=true) (l : u≤4*n) :
    queue n a b (2+u)=queued (run x) n u := by
  rw [strip a b l,queued,g.bitAt _ l,Block.pending,List.append_assoc]
  cases a <;> cases b <;> first | rfl | contradiction

theorem Loaded.missed (g : Loaded x n a b) (h : (a || b)=true) (e : k<n) :
    (Fifo.config source (word n a b) (4*k+3)).phase=target.mark ∧
    queue n a b (4*k+3)=queued (run x) n (4*k+1) ∧
    (queue n a b (4*k+3)).head?=some false ∧ ¬marked n a b (4*k+3) := by
  have z := miss a b e
  refine ⟨z.1,?_,z.2⟩
  rw [show 4*k+3=2+(4*k+1) by omega]
  exact g.pending h (by omega)

theorem Loaded.marked (g : Loaded x n a b) (k : Nat) (l : u≤4*n) :
    let v := bit (run x) (4*n) k u
    (Block.marked n a b (4*n+(4*k+3)) ↔ v=true) ∧
    queue n a b (4*n+(4*k+3))=(if v then [true] else []) ∧
    queue n a b (4*n+4*(k+1))=written v ∧
    Raw (aperture x (4*n) (k+1)) v := by
  have e := (Ready.feedback g k l).2.2
  dsimp only
  refine ⟨?_,?_,?_,e⟩
  · rw [marks,g.bitAt _ l]
    exact and_iff_left (And.intro (by omega) (by omega))
  · rw [arrivesAgain,g.bitAt _ l]
  rw [returning,g.bitAt _ l]

theorem Loaded.returned (g : Loaded x n a b) (k : Nat) :
    queue n a b (4*n+4*(k+1))=written (child x (4*n) (k+1)) ∧
    (Block.marked n a b (4*n+(4*k+3)) ↔ occupied x (4*n) (k+1)) := by
  obtain ⟨e,_,z,r⟩ := g.marked k (u:=0) (by omega)
  have y : child x (4*n) (k+1)=bit (run x) (4*n) k 0 := by
    rw [Ready.child g]
    exact (Ready.writer g _).symm.trans (Ready.feedback g _ (by omega : 0≤4*n)).2.1
  rw [y]
  exact ⟨z,e.trans r.2.2.2.2.symm⟩

end Rule30.HiddenTile.Ivy.Bud.Block
