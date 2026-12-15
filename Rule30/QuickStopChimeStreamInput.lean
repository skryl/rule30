import Rule30.QuickStopChimeStream

/-! The empty payload gives exactly the two original rows.
A nonempty payload starts at site 4096, in literal triples.
The last three ones are a copy of the two-tick header. -/
namespace Rule30.Quick.Stop.Free.Port.Chime.Stream
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock Top)

def top (s : Tape) : Int := if s.u=[] then 75 else 4096+↑(tail s).length
def start (s : Tape) : Row := fun i =>
  if s.u=[] ∨ i<4096 then Chime.start s.b i else
  if i≥top s then (7:Nat).testBit (i-top s).toNat else
    ((tail s)[(i-4096).toNat]?).getD false

def read (x : Row) (n : Nat) : Tape :=
  take (x 73::x 71::List.ofFn fun j : Fin n => x (4096+↑j.val))
def code : Encoding where
  left := Port.code.left
  right := Port.code.right
  start _ := -4
  data w := List.ofFn fun i : Fin (4103+(tail (take w)).length) =>
    start (take w) (-4+↑i.val)

variable (s : Tape)

theorem bare (b : Bool) : start ⟨b,[]⟩=Chime.start b := by
  funext i
  rw [start,if_pos (.inl rfl)]

theorem same {i : Int} (l : i<4096) : start s i=Chime.start s.b i :=
  if_pos (.inr l)

theorem ready : Primed (start s) := by
  constructor
  · intro j
    rw [same s (by omega),(Chime.ready _).1]
  rw [←(Chime.ready s.b).2]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,same s (by omega)]

theorem east {n : Nat} (l : n<4096) : Upper (start s) n (load s.b) := by
  intro i hi
  rw [same _ (by omega)]
  exact Port.east _ n _ hi

theorem switch (b : Bool) (u : Word) :
    Flare.Copy.flip (start ⟨b,u⟩) 71=start ⟨!b,u⟩ := by
  funext i
  by_cases h : i<4096
  · have g := congrFun (Chime.switch b) i
    unfold Flare.Copy.flip at g ⊢
    rw [same _ h,same _ h]
    exact g
  rw [Flare.Copy.flip,if_neg (by omega),start,start]
  simp only [h,or_false]
  by_cases e : u=[]
  · subst u
    rw [if_pos rfl,if_pos rfl,(Chime.right _).2 _ (by omega),(Chime.right _).2 _ (by omega)]
  rw [if_neg e,if_neg e]
  rfl

theorem outer : Top (start s) (top s) 7 := by
  intro i
  by_cases e : s.u=[]
  · rw [start,if_pos (.inl e),top,if_pos e]
    have h : (word s.b)>>>36=7 := by cases s.b <;> decide
    rw [←h,Nat.testBit_shiftRight,←Chime.upper s.b (36+i),show (39:Int)+↑(36+i:Nat)=75+↑i by omega]
  have y : 4096≤top s := by rw [top,if_neg e];omega
  rw [start,if_neg (by intro p;exact p.elim e (by omega)),if_pos (by omega),show (top s+↑i-top s).toNat=i by omega]

theorem endRow : Flare.Prefix.End (start s) (top s+2) := by
  constructor
  · exact (outer s 2).trans (by decide)
  intro i h
  rw [show i=top s+↑(i-top s).toNat by omega,outer]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7<2^3)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem value {i : Nat} (l : i<(tail s).length) :
    start s (4096+↑i)=(tail s)[i] := by
  have h : s.u≠[] := by intro e;simp [tail,e,guard,pad] at l
  rw [start,if_neg (by intro p;exact p.elim h (by omega)),top,if_neg h,if_neg (by omega),
    show ((4096:Int)+↑i-4096).toNat=i by omega,List.getElem?_eq_getElem l];rfl

theorem initial : read (start s) (tail s).length=s := by
  have g : (List.ofFn fun i : Fin (tail s).length =>
      start s (4096+↑i.val))=tail s := by
    apply List.ext_getElem (by rw [List.length_ofFn])
    intro i hi hv
    rw [List.getElem_ofFn,value s hv]
  rw [read,g,same _ (by decide),same _ (by decide),
      (Chime.initial _).1,(Chime.initial _).2.1]
  exact back s

theorem decoded (r : Int) (h : Flare.Prefix.End (start s) r) :
    read (start s) (r-4098).toNat=s := by
  have y := (endRow s).unique h
  have v : (r-4098).toNat=(tail s).length := by
    by_cases e : s.u=[]
    · rw [top,if_pos e] at y
      simp [tail,e,pad,guard];omega
    rw [top,if_neg e] at y
    omega
  rw [v,initial]

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<code.start w from lo)]
    let j := (-4-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Port.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,(ready _).1]
    rfl
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=4103+(tail (take w)).length := by rw [code,List.length_ofFn]
  have r : code.start w= -4 := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,r] at h
    rw [(endRow _).2 _ (by unfold top;split <;> omega)]
    exact (show ∀ j,(⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

end Rule30.Quick.Stop.Free.Port.Chime.Stream
