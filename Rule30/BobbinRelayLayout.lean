import Rule30.BobbinLanesRay

/-!
Each western strip is selected by just one input letter. The blank
letter leaves the silent return unchanged. The other letter places
the portion of one copy instruction needed to witness its first report.
No prefix scan enters the installer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Birch (Exterior)
open Lanes (timed pole extent)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 750000

def edge (k : Nat) := pole (3*k)
def slot (j : Int) := (-61787-j).toNat/208611
def letter (w : Word) (k : Nat) := w[k]?.getD false
def template (b : Bool) (k : Nat) := if b then timed k else Tag.base
def row (w : Word) : Row := fun j => template (letter w (slot j)) (slot j) j
def Clear (w : Word) (k : Nat) := ∀ i<k, letter w i=false
def First (w : Word) (k : Nat) := Clear w k ∧ letter w k=true

variable {j : Int} {w v : Word} {k a d : Nat}

theorem address (k : Nat) : edge k= -61787-208611*↑k := by
  unfold edge pole extent
  omega

theorem selected (k : Nat) : slot (edge k)=k := by rw [address];unfold slot;omega

theorem upper (h : edge (k+1)<j) : slot j≤k := by
  rw [address] at h
  unfold slot
  omega

theorem lower (h : j≤edge k) : k≤slot j := by
  rw [address] at h
  unfold slot
  omega

theorem outside (h : edge k<j) (b : Bool) : template b k j=Tag.base j := by
  cases b
  · rfl
  exact (Lanes.right k).2 _ h

theorem tail (h : j≤edge w.length) : row w j=Tag.base j := by
  rw [row,letter,List.getElem?_eq_none (lower h)]
  rfl

theorem oneLetter (e : letter w (slot j)=letter v (slot j)) : row w j=row v j := by
  rw [row,row,e]

theorem separates (w v : Word) (k : Nat) :
    row w (edge k)=row v (edge k) ↔ letter w k=letter v k := by
  rw [row,row,selected]
  have ne : timed k (edge k)≠Tag.base (edge k) := (Lanes.right k).1
  cases letter w k <;> cases letter v k <;> simp [template,ne,Ne.symm ne]

theorem cutoff (g : Clear w k) (h : edge (k+1)<j) :
    row w j=template (letter w k) k j := by
  by_cases a : slot j=k
  · rw [row,a]
  have b := upper h
  have c : edge k<j := by
    apply Decidable.byContradiction;intro l
    have := lower (Int.le_of_not_gt l)
    omega
  rw [row,g _ (by omega),outside c]
  rfl

theorem silentRow (g : ∀ i, letter w i=false) : row w=Tag.base := by
  funext j
  rw [row,g]
  rfl

def need (w : Word) := 61787+208611*w.length
def padding (d : Nat) (w : Word) := need w + (d - need w%d)
def width (a d : Nat) (w : Word) := a+padding d w

theorem pad (l : 0<d) (w : Word) :
    need w≤padding d w ∧ padding d w≤need w+d ∧ padding d w%d=0 := by
  have t := Nat.mod_lt (need w) l
  refine ⟨by unfold padding;omega,by unfold padding;omega,?_⟩
  rw [padding,←Nat.mod_add_mod,
    show need w%d+(d-need w%d)=d by omega,Nat.mod_self]

def encode (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => deck repeatN 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start w := -↑(width a d w)
  data w := List.ofFn fun i : Fin (width a d w+11) => row w (-↑(width a d w)+↑i.val)

theorem west (l : 0<d) (h : Exterior (deck repeatN 0) a d) (w : Word) (i : Nat) :
    deck repeatN 0 (-1-↑(a+i%d))=row w (-1-↑(width a d w+i)) := by
  obtain ⟨u,_,z⟩ := pad l w
  have b : -1-↑(width a d w+i)≤edge w.length := by
    rw [address]
    unfold width;unfold need at u;omega
  have q : (padding d w+i)%d=i%d := by rw [←Nat.mod_add_mod,z,Nat.zero_add]
  rw [tail b,Tag.base,pack,if_pos (by omega),width,Nat.add_assoc,
      ←h.read l (padding d w+i),q]

theorem east (w : Word) (g : 11≤j) : row w j=false := by
  rw [row,outside (by rw [address];omega),Tag.base,pack,if_neg (by omega)]
  have h : data (entry 0)<2^11 := by decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))

theorem loaded (l : 0<d) (h : Exterior (deck repeatN 0) a d) (w : Word) :
    (encode a d l).row w=row w := by
  funext j
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [west l h w,show (-1:Int)-↑(width a d w+(-↑(width a d w)-j-1).toNat)=j by omega]
  split
  · rw [show -(↑(width a d w):Int)+↑(j- -↑(width a d w)).toNat=j by omega]
  rw [east w (by omega)]
  simp [Period.read]

theorem common : ∃ e : Encoding,∃ c : Nat,∀ w,
    e.row w=row w ∧ (e.data w).length≤c+208611*w.length := by
  have r : Station.Repeats repeatN 0 1 := ⟨by decide,fun _ _ => rfl⟩
  obtain ⟨a,d,l,_,h⟩ := r.exterior
  refine ⟨encode a d l,a+d+61798,fun w => ⟨loaded l h w,?_⟩⟩
  rw [encode,List.length_ofFn]
  have g := (pad l w).2.1
  unfold width;unfold need at g;omega

end Rule30.ForwardLoom.Bobbin.Relay
