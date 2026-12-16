import Rule30.QueueVetoLastRoute
import Rule30.CopperGuardForkSocket
import Rule30.WatchHeadCanalCode

/-! A literal input strip and raw expanded table between two
fixed periodic exteriors. The initial row requires no trial
execution, no command timing and no inverse evolution. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open Ruler (frame)
open Copper.GuardFork (Socket)
open Queue.Binary (Loaded)

def encode (p : Program) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := -↑(input w).length
  data w := input w++Queue.Fast.raw (expand p)

def socket (p : Program) : Socket := ⟨expand p,0,0,0⟩

def epoch (w : Word) := age 0 (input w)

variable (p : Program) (w : Word)

theorem left : Lower ((encode p).row w) (-↑(input w).length-1) 0 := by
  intro i
  rw [Encoding.row]
  dsimp only [encode]
  rw [if_pos (by omega),wall_read]
  congr 1;omega

theorem literal (i : Nat) (l : i<(input w).length) :
    (encode p).row w (-↑(input w).length+↑i)=(input w)[i] := by
  rw [Encoding.row]
  dsimp only [encode]
  rw [if_neg (by omega),show (-↑(input w).length+↑i- -↑(input w).length : Int).toNat=i by omega,
    dif_pos (by rw [List.length_append];omega)]
  simp [List.getElem_append_left l]

theorem right (i : Int) (l : 0≤i) : (encode p).row w i=(socket p).base i := by
  rw [Encoding.row]
  dsimp only [encode]
  rw [if_neg (by omega),show (i- -↑(input w).length).toNat=(input w).length+i.toNat by omega,
    Socket.base,if_neg (by omega)]
  change _=((Queue.Fast.raw (expand p))[i.toNat]?).getD false
  split
  · rename_i h
    rw [List.length_append] at h
    simp [Nat.add_sub_cancel_left,List.getElem_append_right (show (input w).length≤(input w).length+i.toNat by omega),
      List.getElem?_eq_getElem (show i.toNat<(Queue.Fast.raw (expand p)).length by omega)]
  rename_i h
  rw [List.length_append] at h
  rw [List.getElem?_eq_none (by omega)]
  simp [Period.read]

def origin : Clock where
  x := (encode p).row w
  d := 0
  P := (socket p).period
  E := 0
  H i l := by
    rw [Ruler.same (right p w) _ _ l,(socket p).returns _ l,right _ _ _ l]
  B j := Copper.locate ((encode p).row w) 0 (-↑(input w).length-1) ((socket p).period*2^j)
  L j := Copper.found (left p w) (by omega) ((socket p).dyad j)

def clock : Clock where
  x := (origin p w).row (epoch w)
  d := 0
  P := (origin p w).P
  E := epoch w
  H i l := by
    have h : (origin p w).d≤i := l
    rw [Ruler.same ((origin p w).fixed (epoch w)) _ _ h,
      (origin p w).fixed _ _ h]
    exact (origin p w).H i l
  B := (origin p w).distance
  L j := by
    have a := ((origin p w).front (epoch w) j).1
    rw [Clock.add] at a
    exact a

theorem loaded : Loaded (clock p w) (expand p) := by
  rw [Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change (origin p w).row (epoch w) (0+↑i)=_
  rw [(origin p w).fixed _ _ (show 0≤ (0:Int)+↑i by omega)]
  change (encode p).row w (0+↑i)=_
  rw [right _ _ _ (by omega),Socket.base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw (expand p))[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem row (t : Nat) :
    (clock p w).row t=(origin p w).row (epoch w+t) := by
  rw [Clock.add];rfl

theorem tap (j : Nat) : (clock p w).tap j=(origin p w).tap j := by
  apply ((clock p w).change j).unique
  rw [row]
  exact (origin p w).front _ _

end Rule30.QueueVeto.Last
