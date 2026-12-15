import Rule30.SparseTagFence
import Rule30.SparseTagArchive

/-!
Beyond the comparison's protected half line, store a copy of the
input in the advancing right edge. The right exterior is now blank.
The two periodic exteriors and the detector are fixed for all words.
-/
namespace Rule30.SparseTag.Preview


def archive (w : Bits) := Archive.ahead (Archive.message w) (edge w)

def combined (w : Bits) : Row := fun i =>
  if i≤↑(fence w) then carrier w i
  else if i≤↑(edge w) then (archive w)[(↑(edge w)-i).toNat]?.getD false
  else false

def start (w : Bits) := HiddenTile.Balance.base (capacity w) (packets w).length

def patch (w : Bits) := List.ofFn fun k : Fin (↑(edge w)+1-start w).toNat =>
  combined w (start w+↑k.val)

def code : Encoding where
  left := HiddenTile.Station.code.left
  right := ⟨[false],by decide⟩
  start := start
  data := patch

theorem encoded (w : Bits) : code.row w=combined w := by
  have s : start w<0 := by unfold start HiddenTile.Balance.base;omega
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i lo
    rw [combined,if_pos (by omega),carrier,←HiddenTile.Balance.encoded,Encoding.row]
    dsimp only [HiddenTile.Balance.code,start] at *
    rw [if_pos lo]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start w+↑(i-start w).toNat=i by omega]
  rename_i b
  simp only [patch,List.length_ofFn] at b
  have : fence w≤edge w := by unfold edge;omega
  rw [combined,if_neg (by omega),if_neg (by omega)]
  simp [Period.read]

theorem intact (w : Bits) : Intact w (code.row w) := by
  intro i l
  rw [encoded,combined,if_pos l]

theorem correct (w : Bits) : Reaches (CTS.initial program w) ↔
    HiddenTile.Balance.detector.eventually (code.row w) :=
  (intact w).exact

theorem lengthRays (x : Row) (i : Int) (n : Nat) : (Archive.rays x i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Archive.rays,List.length_cons,ih]

theorem indexRays (x : Row) (i : Int) (n j : Nat) (l : j<(Archive.rays x i n).length) :
    (Archive.rays x i n)[j]=x (i-j) := by
  induction n generalizing i j with
  | zero => rw [lengthRays] at l;omega
  | succ n ih =>
    cases j with
    | zero => simp [Archive.rays]
    | succ j =>
      simp only [Archive.rays,List.getElem_cons_succ]
      rw [ih,show i-1-↑j=i-↑(j+1:Nat) by omega]

theorem held (w : Bits) :
    Archive.rays (code.row w) (edge w) (2*w.length+2)=archive w := by
  have g : (archive w).length=2*w.length+2 := (Archive.outset w _).1
  apply List.ext_getElem
  · rw [lengthRays,g]
  intro i l m
  rw [indexRays,encoded,combined,if_neg (by unfold edge;omega),if_pos (by omega),
    show (↑(edge w)-(↑(edge w)-↑i):Int).toNat=i by omega,List.getElem?_eq_getElem m]
  rfl

theorem stored (w : Bits) : Archive.Stored (code.row w) (edge w) w := by
  refine ⟨⟨?_,?_⟩,by unfold edge;omega,held w⟩
  · have a := congrArg List.head? (held w)
    have e : (archive w).head?=some true := (Archive.outset w _).2
    rw [e,Archive.rays,List.head?_cons] at a
    exact Option.some.inj a
  intro i h
  have u : fence w≤edge w := by unfold edge;omega
  rw [encoded,combined,if_neg (by omega),if_neg (by omega)]

theorem patchLength (w : Bits) :
    (code.data w).length=edge w+1+4*lock w+8 := by
  simp only [code,patch,List.length_ofFn,start,HiddenTile.Balance.base,lock]
  omega

theorem boundedPatch (w : Bits) : (code.data w).length≤83000*bound w.length := by
  have := room w
  have := boundSize w (Nat.le_refl _)
  rw [patchLength,lockAt,edge,fence]
  omega

end Rule30.SparseTag.Preview
