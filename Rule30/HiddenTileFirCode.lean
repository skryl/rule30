import Rule30.HiddenTileFirPort

/-! A finite patch with fixed periodic exteriors. At fixed first
tape bit the two values of the second tape bit differ on precisely
its physical input tap. -/
namespace Rule30.HiddenTile.Fir
open Difference.Pivot
open Difference.Pivot.Port (Card applyAll duration origin contact pack)
open Rotor.Front.Pair.Compass.Queue.Flare

def deck (w : List Bool) := Port.cards (w.drop 4)
def raw (a b l r : Bool) (cs : List Card) :=
  attach a b (offset cs.length) (Port.chain l r (width cs.length) cs)
def board (w : List Bool) :=
  raw (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false) (w[3]?.getD false) (deck w)
def input (a b l r : Bool) (cs : List Card) := a::b::l::r::pack cs
def code := Restart.install (fun w => size (deck w).length)
  (fun w => offset (deck w).length+4989) board
def load (a b l r : Bool) (cs : List Card) := code.row (input a b l r cs)

theorem unpack (a b l r : Bool) (cs : List Card) :
    deck (input a b l r cs)=cs := Port.unpack cs

theorem placed (a b l r : Bool) (cs : List Card) (i : Int) (hi : i<offset cs.length+4989) :
    load a b l r cs i=raw a b l r cs i := by
  have z : ∀ w, Restart.Past (board w) (Restart.base (size (deck w).length)) :=
    fun w => west (cs:=deck w) (Port.west _ _ _ _)
  have h := Restart.installed (size:=fun w => size (deck w).length)
    (endAt:=fun w => offset (deck w).length+4989) (row:=board) (w:=input a b l r cs)
    (z _)
  change ∀ i,i<offset (deck (input a b l r cs)).length+4989 →
    load a b l r cs i=raw a b l r (deck (input a b l r cs)) i at h
  rw [unpack] at h
  exact h i hi

theorem initial (a b l r : Bool) (cs : List Card) : Set (load a b l r cs) a b l r cs := by
  intro i hi
  rw [←attach_view,view,placed _ _ _ _ _ _ (by omega)]
  rfl

theorem above (a b l r : Bool) (cs : List Card) (i : Int) (hi : offset cs.length+4989≤i) :
    load a b l r cs i=Station.code.right.read (i-(offset cs.length+4989)).toNat := by
  have q := Register.abovePatch (fun w => size (deck w).length)
    (fun w => offset (deck w).length+4989) board (input a b l r cs) i
    (by simp only [unpack];omega)
    (by simp only [unpack];unfold offset origin Port.port Port.center;omega)
  simp only [unpack] at q
  exact q

theorem oneBit (a l r : Bool) (cs : List Card) :
    Mast.flip (load a false l r cs) (offset cs.length+(45+↑(Retry.second a)))=
      load a true l r cs := by
  have u : (45:Int)+↑(Retry.second a)<4989 := by cases a <;> decide
  funext i
  rw [Mast.flip]
  by_cases g : i<offset cs.length+4989
  · rw [placed _ _ _ _ _ _ g,placed _ _ _ _ _ _ g,raw,raw,attach,attach]
    by_cases e : i<offset cs.length-4850
    · rw [if_pos e,if_pos e,if_neg (by omega)]
    rw [if_neg e,if_neg e]
    simp only [show (i=offset cs.length+(45+↑(Retry.second a)))=
      (i-offset cs.length=45+↑(Retry.second a)) by apply propext;omega]
    exact congrFun (Reed.oneBit a) _
  rw [if_neg (by omega),above _ _ _ _ _ _ (by omega),above _ _ _ _ _ _ (by omega)]

theorem bounds (a b l r : Bool) (cs : List Card) :
    offset cs.length=54233+87*↑cs.length ∧ date cs.length=373345+551*cs.length ∧
    (code.data (input a b l r cs)).length=1552636+2291*cs.length := by
  simp only [code,Restart.install,List.length_ofFn,unpack]
  unfold offset origin Port.port Port.center size date contact width duration Buffer.spanTime Restart.base
  omega

theorem encoded (a b l r : Bool) (cs : List Card) :
    detector.eventually (load a b l r cs) ↔ answer l r (applyAll b cs)=true :=
  (initial _ _ _ _ _).accept

theorem opposite (a l r : Bool) (as cs : List Card) (u : Port.Live as) :
    let j := origin (width (as++cs).length) cs.length
    run (load a false l r (as++cs)) (4852+duration as.length) j=
      (!run (load a true l r (as++cs)) (4852+duration as.length) j) := by
  dsimp only
  rw [(stages as cs (initial _ _ _ _ _)).1,(stages as cs (initial _ _ _ _ _)).1]
  exact Port.dual u true

end Rule30.HiddenTile.Fir
