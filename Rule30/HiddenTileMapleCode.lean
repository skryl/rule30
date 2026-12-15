import Rule30.HiddenTileMapleAlarm

/-! A linear finite patch with fixed periodic exteriors. The initial
selector is one site. Each later card is supplied by two data bits.
All decisions are left to the autonomous forward orbit. -/
namespace Rule30.HiddenTile.Maple
open Rotor.Front.Pair.Compass.Queue.Flare
open Difference.Pivot.Port (Card applyAll pack cards unpack)
open Restart (Bits)

def send (s : Bool) (cs : List Card) : Row := fun i =>
  if i<start cs.length then line (start cs.length) cs (deck (width cs.length)) i
  else if i=start cs.length then s else false

def raw (w : Bits) := cards w.tail
def board (w : Bits) := send (w.head?.getD false) (raw w)
def size (k : Nat) := 294+121106*k

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (raw w).length) => board w (site 0+↑i.val)

def load (s : Bool) (cs : List Card) := code.row (s::pack cs)

theorem sent (s : Bool) (cs : List Card) :
    State (send s cs) (start cs.length) s cs (deck (width cs.length)) := by
  constructor
  · simp [send]
  intro i hi
  rw [send,if_pos hi]

theorem last (k : Nat) : start k+1=site 0+↑(size k) := by
  unfold start anchor Key.tap Key.address gate width size site
  omega

theorem encoded (w : Bits) : code.row w=board w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [board,(sent ..).armed.1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  have z := last (raw w).length
  rw [board,send,if_neg (by omega),if_neg (by omega)]
  simp [Watched.code,Period.read]

theorem installed (s : Bool) (cs : List Card) : load s cs=send s cs := by
  rw [load,encoded,board,raw,List.tail_cons,unpack]
  rfl

theorem initial (s : Bool) (cs : List Card) :
    State (load s cs) (start cs.length) s cs (deck (width cs.length)) := by
  rw [installed]
  exact sent s cs

theorem above (s : Bool) (cs : List Card) (i : Int) (l : start cs.length<i) :
    load s cs i=false := by
  rw [installed,send,if_neg (by omega),if_neg (by omega)]

theorem single (cs : List Card) :
    Mast.flip (load false cs) (start cs.length)=load true cs := by
  funext i
  rcases Int.lt_trichotomy i (start cs.length) with l|e|u
  · rw [Mast.flip,if_neg (by omega),(initial false _).2 _ l,(initial true _).2 _ l]
  · rw [e,Mast.flip,if_pos rfl,(initial false _).1,(initial true _).1];rfl
  rw [Mast.flip,if_neg (by omega),above _ _ _ u,above _ _ _ u]

theorem controls (s : Bool) (cs : List Card) :
    (Prefix.alarm.eventually (load s cs) ↔ applyAll s cs=true) ∧
    (Column.detects (load s cs) ↔ applyAll s cs=true) ∧
    ((∃t,Column.Heartbeat.lost (load s cs) t) ↔ applyAll s cs=true) :=
  ⟨(initial _ _).accept,(initial _ _).pair,(initial _ _).clock⟩

theorem bounds (s : Bool) (cs : List Card) :
    start cs.length=302+121106*↑cs.length ∧ date cs.length=600+237787*cs.length ∧
    (code.data (s::pack cs)).length=294+121106*cs.length := by
  simp only [code,List.length_ofFn,raw,List.tail_cons,unpack]
  unfold start anchor Key.tap Key.address gate size date due elapsed width
  omega

end Rule30.HiddenTile.Maple
