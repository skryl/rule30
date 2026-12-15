import Rule30.SparseTagShield

/-!
The entire right edge beyond the alarm encodes just the input
length. Only the positions strictly below the edge hold payload.
For a fixed length both the edge location and its data are fixed.
-/
namespace Rule30.SparseTag.Shared

open HiddenTile

def top (n : Nat) := (Curtain.top (Curtain.size (room n))).toNat
def edge (n : Nat) := top n+2*n+1

theorem topAt (n : Nat) : (↑(top n):Int)=Curtain.top (Curtain.size (room n)) := by
  unfold top Curtain.top Curtain.size
  omega

theorem margin (n : Nat) : 1≤top n ∧ edge n≤14000*band n := by
  have := budget n
  unfold edge top Curtain.top Curtain.size Curtain.budget
  omega

def tag (n : Nat) := List.replicate n false
def face (n : Nat) := Archive.ahead (Archive.message (tag n)) (edge n)
def base (w : Bits) := Restart.base (length w)
def raw (w : Bits) : Row := fun i =>
  if i<↑(top w.length) then Curtain.chain (plan w) i
  else (face w.length)[(↑(edge w.length)-i).toNat]?.getD false

def patch (w : Bits) :=
  List.ofFn fun j : Fin (↑(edge w.length)+1-base w).toNat => raw w (base w+↑j.val)

def code : Encoding where
  left := Difference.west
  right := ⟨[false],by decide⟩
  start := base
  data := patch


theorem patchSize (w : Bits) :
    (code.data w).length=edge w.length+23+4*length w := by
  simp only [code,patch,List.length_ofFn,base,Restart.base]
  omega

theorem linear (w : Bits) :
    (code.data w).length≤2254000*(64*w.length+200)+23 := by
  rw [patchSize]
  have := budget w.length
  have := margin w.length
  have := cost w
  omega

theorem placed (w : Bits) (i : Int) (l : base w≤i) (u : i≤↑(edge w.length)) :
    code.row w i=raw w i := by
  rw [Encoding.row]
  dsimp only [code]
  rw [if_neg (by omega),dif_pos (by rw [patch,List.length_ofFn];omega)]
  simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
  rw [show base w+↑(i-base w).toNat=i by omega]

theorem installed (w : Bits) : Loaded w (code.row w) := by
  intro i hi
  have e : (↑(top w.length):Int)=↑(Curtain.width (plan w))-11 := by
    rw [topAt,plan,Curtain.width]
    dsimp only
    rw [width];rfl
  by_cases l : base w≤i
  · rw [placed _ _ l (by unfold edge;omega),raw,if_pos (by omega)]
  rw [←Curtain.initial plan w i hi]
  rw [Encoding.row,Encoding.row]
  dsimp only [code,Curtain.code,Restart.install]
  rw [if_pos (by omega),if_pos (show i<Restart.base (Curtain.duration (plan w)) from Int.lt_of_not_ge l)]
  rfl


theorem held (w : Bits) :
    Archive.rays (code.row w) (edge w.length) (2*w.length+2)=face w.length := by
  have a : (face w.length).length=2*w.length+2 := by
    rw [face,(Archive.outset _ _).1,tag,List.length_replicate]
  apply List.ext_getElem
  · rw [Preview.lengthRays,a]
  intro i l m
  rw [Preview.indexRays,placed _ _ (by unfold edge base Restart.base;omega) (by omega),
    raw,if_neg (by unfold edge;omega),
    show (↑(edge w.length)-(↑(edge w.length)-↑i):Int).toNat=i by omega,
    List.getElem?_eq_getElem m]
  rfl


theorem stored (w : Bits) : Archive.Stored (code.row w) (edge w.length) (tag w.length) := by
  have s : (tag w.length).length=w.length := List.length_replicate
  refine ⟨⟨?_,?_⟩,by unfold edge;omega,by rw [s];exact held w⟩
  · have a := congrArg List.head? (held w)
    have e : (face w.length).head?=some true := (Archive.outset _ _).2
    rw [e,Archive.rays,List.head?_cons] at a
    exact Option.some.inj a
  intro i h
  rw [Encoding.row]
  dsimp only [code]
  rw [if_neg (by unfold base Restart.base;omega),dif_neg (by
    rw [patch,List.length_ofFn];unfold base Restart.base;omega)]
  simp [Period.read]

end Rule30.SparseTag.Shared
