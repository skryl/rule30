import Rule30.ForwardLoomBendWheelExterior
import Rule30.ForwardLoomBendWheelFinal

/-! One western period, one blank east and a linearly bounded patch
for every finite program. The period is independent of the maps,
the number of turns and the initial register. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot encode)
open HiddenTile.Twig (Feed state)
open HiddenTile.Fir (view)
open Rotor.Front.Pair.Compass (bit)

structure Job where
  maps : Feed
  turns : Nat
  input : Slot

def seed (p : Job) := view (Twig.fill (load p.maps 0 p.turns) p.input) (-16856)
def width (p : Job) := depth (anchor p.turns)
def size (p : Job) := 16864+width p
def left : Period := ⟨List.ofFn (fun k : Fin 101 => bit (16-↑k.val)),
  by rw [List.length_ofFn];decide⟩

private def patch (a b : List Bool → Nat) (y : List Bool → Row) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start w := -↑(a w)
  data w := List.ofFn fun k : Fin (b w) => y w (-↑(a w)+↑k.val)

def compiler (p : List Bool → Job) : Encoding :=
  patch (fun w => width (p w)) (fun w => size (p w)) (fun w => seed (p w))

theorem Job.loaded (p : Job) : Script (seed p) p.maps 0 p.turns p.input := by
  have e : Ivy.machine (seed p)=Twig.fill (load p.maps 0 p.turns) p.input := by
    funext j
    rw [Ivy.machine,seed,view,view,show (-16856:Int)+(16856+j)=j by omega]
  rw [Script,e]
  exact Twig.initial (fun _ => load p.maps 0 p.turns) 0 p.input

theorem Job.common (a b : Job) (l : a.turns=b.turns) (h : a.maps=b.maps)
    (j : Int) (u : j<16856) : seed a j=seed b j := by
  rw [seed,seed,l,h,view,view,Twig.fill,Twig.fill,if_pos (by omega),if_pos (by omega)]

theorem left.read (k : Nat) : left.read k=bit (16-↑k) := by
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact bit.same (by omega)

variable (p : List Bool → Job) (w : List Bool)

theorem compiler.size : ((compiler p).data w).length≤26*anchor (p w).turns+16965 := by
  rw [compiler,patch,List.length_ofFn,Stop.size,width]
  have := bounds (anchor (p w).turns)
  omega

private theorem extent (e : Encoding) (v : List Bool) (a b : Nat) (x : Row)
    (h : e.left=left) (s : e.start v= -↑a)
    (d : e.data v=List.ofFn fun k : Fin b => x (-↑a+↑k.val))
    (l : ∀k : Nat,x (-1-↑a-↑k)=bit (16-↑k)) (j : Int) (u : j<↑b-↑a) :
    e.row v j=x j := by
  rw [Encoding.row]
  simp only [h,s,d,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [left.read,←l]
    congr 1;omega
  rw [dif_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]

private theorem enough (a : Nat) {j : Int} (h : j<16864) : j<↑(16864+a)-↑a := by omega

private theorem patch.same (a b : List Bool → Nat) (y : List Bool → Row)
    (v : List Bool) (l : ∀k : Nat,y v (-1-↑(a v)-↑k)=bit (16-↑k))
    (j : Int) (u : j<↑(b v)-↑(a v)) : (patch a b y).row v j=y v j :=
  extent (patch a b y) _ (a v) (b v) (y v) rfl rfl rfl l j u

theorem compiler.same (j : Int) (u : j<16864) : (compiler p).row w j=seed (p w) j :=
  patch.same (fun w => width (p w)) (fun w => Stop.size (p w))
    (fun w => seed (p w)) w (p w).loaded.tail j (enough (width (p w)) u)

theorem compiler.starts :
    Script ((compiler p).row w) (p w).maps 0 (p w).turns (p w).input := by
  constructor
  · intro j u
    rw [Ivy.machine,view,compiler.same _ _ _ (by omega)]
    exact (p w).loaded.base j u
  intro j u
  rw [Ivy.machine,view,compiler.same _ _ _ (by omega)]
  exact (p w).loaded.data j u

theorem compiler.answer (m : Nat) (l : (p w).turns=m+1) (t : Nat) :
    alarm (run ((compiler p).row w)) t ↔
      t=period*m+24616 ∧ state (p w).maps 0 (p w).input m=0 := by
  have h := compiler.starts p w
  rw [l] at h
  exact h.report t

end Rule30.ForwardLoom.Bend.Wheel.Stop
