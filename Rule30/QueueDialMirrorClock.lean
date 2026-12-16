import Rule30.QueueDialMirrorWest

/-! The initial patch is the literal binary input followed by 01. Its first bit selects a nine-cell shift. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def mask (w : Word) := w.headD false
def seam (w : Word) : Int := if mask w then -9 else 0
def cap (w : Word) : Int := seam w+↑w.length+1
def base (w : Word) := w.length+2

def code (z : Nat) : Encoding where
  left := ⟨List.ofFn fun i : Fin 6 => sky (-1-↑i.val),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  data w := w++[false,true]
  start w := seam w-↑z

variable (w : Word)
def origin := (code 0).row w

theorem western (i : Int) (l : i<seam w) : origin w i=sky (i-seam w) := by
  rw [origin,Encoding.row]
  simp only [code,Int.natCast_zero,Int.sub_zero,if_pos l,Period.read,List.get_eq_getElem,
    List.getElem_ofFn,List.length_ofFn]
  unfold sky
  congr 1;apply Fin.ext;simp only [phase];omega

theorem initial (i : Nat) (l : i<w.length) : origin w (seam w+↑i)=w[i] := by
  have g : i<(w++[false,true]).length := by simp;omega
  rw [origin,Encoding.row]
  simp only [code,Int.natCast_zero,Int.sub_zero,if_neg (by omega : ¬seam w+↑i<seam w),
    show (seam w+↑i-seam w).toNat=i by omega,dif_pos g,List.get_eq_getElem,List.getElem_append_left l]

theorem blank (i : Int) (l : cap w<i) : origin w i=false := by
  unfold cap at l
  rw [origin,Encoding.row]
  simp only [code,Int.natCast_zero,Int.sub_zero,if_neg (by omega : ¬i<seam w)]
  split
  · rename_i h;simp at h;omega
  simp [Watched.code,Period.read]

theorem change (j : Nat) : frame (origin w) (2^j) (seam w+anchor j)≠origin w (seam w+anchor j) := by
  have g := far j
  have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
  rw [boundary _ _ (western w) _ _ (by omega),western w _ (by omega),show seam w+anchor j-seam w=anchor j by omega]
  exact transient j

def clock : Clock where
  x := origin w
  d := cap w
  P := 1
  E := 0
  H i l := by
    by_cases e : i=cap w
    · rw [e];exact (Pulse.dark (blank w) 1).1
    have g : cap w<i := by omega
    exact ((Pulse.dark (blank w) 1).2 _ g).trans (blank w _ g).symm
  B j := (cap w-(seam w+anchor j)).toNat
  L j := by
    have g := far j
    have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
    rw [Nat.one_mul,show cap w-↑(cap w-(seam w+anchor j)).toNat=seam w+anchor j by unfold cap;omega]
    exact change w j

theorem descent (j : Nat) : (clock w).tap j≤cap w-↑j := by
  induction j with
  | zero =>
    change cap w-↑((clock w).distance 0)≤_
    omega
  | succ j ih =>
    have := (clock w).decrease j
    omega

theorem negative (j : Nat) (l : base w≤j) : (clock w).tap j<seam w := by
  have h := descent w j
  unfold base at l
  unfold cap at h
  omega

theorem bias (i : Int) (l : i<seam w) : (clock w).x i=(sky i ^^ mask w) := by
  change origin w i=_
  rw [western w i l,seam]
  cases mask w
  · simp
  simp only [if_true,show i- -9=i+9 by omega,flipped,Bool.xor_true]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
