import Rule30.QueueDialDuskWest

/-! Equal encoded headers share every tap in the moving field. A one-bit phase, installed separately, distinguishes the original inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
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

def mask (w : Word) := w[1]?.getD false
def toggle (j : Nat) := decide (j=1 ∨ j=3 ∨ j=6 ∨ j=8)
def hide (m : Bool) : Nat → Word → Word
  | _,[] => []
  | j,b::v => (b ^^ (m && toggle j))::hide m ((j+1)%10) v

theorem undo (m : Bool) (i : Nat) (v : Word) : hide m i (hide m i v)=v := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [hide,hide,ih];cases b <;> cases (m && toggle i) <;> rfl

theorem extent (m : Bool) (i : Nat) (v : Word) : (hide m i v).length=v.length := by
  induction v generalizing i <;> simp_all only [hide,List.length_cons]

variable (w : Word)
def label := hide (mask w) 0 w
def cap : Int := ↑w.length+1
def base := w.length+70
def initial : Row := fun i =>
  if i<0 then sky i else ((label w++[false,true])[i.toNat]?).getD false

theorem western (i : Int) (l : i<0) : initial w i=sky (i-0) := by
  rw [initial,if_pos l,Int.sub_zero]

theorem literal (i : Nat) (l : i<(label w).length) : initial w i=(label w)[i] := by
  rw [initial,if_neg (by omega),show (↑i:Int).toNat=i by omega,
    List.getElem?_eq_getElem (by simp;omega),List.getElem_append_left l];rfl

theorem blank (i : Int) (l : cap w<i) : initial w i=false := by
  unfold cap at l
  have f : (label w++[false,true]).length≤i.toNat := by simp [label,extent];omega
  rw [initial,if_neg (by omega),List.getElem?_eq_none f]
  rfl

theorem change (j : Nat) : frame (initial w) (2^j) ((0:Int)+anchor j)≠initial w ((0:Int)+anchor j) := by
  have g := far j
  have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
  rw [boundary _ _ (western w) _ _ (by omega),western w _ (by omega),show (0:Int)+anchor j-(0:Int)=anchor j by omega]
  exact transient j

def clock : Clock where
  x := initial w
  d := cap w
  P := 1
  E := 0
  H i l := by
    by_cases e : i=cap w
    · rw [e];exact (Pulse.dark (blank w) 1).1
    have g : cap w<i := by omega
    exact ((Pulse.dark (blank w) 1).2 _ g).trans (blank w _ g).symm
  B j := (cap w-((0:Int)+anchor j)).toNat
  L j := by
    have g := far j
    have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
    rw [Nat.one_mul,show cap w-↑(cap w-((0:Int)+anchor j)).toNat=(0:Int)+anchor j by unfold cap;omega]
    exact change w j

theorem descent (j : Nat) : (clock w).tap j≤cap w-↑j := by
  induction j with
  | zero =>
    change cap w-↑((clock w).distance 0)≤_
    omega
  | succ j ih =>
    have := (clock w).decrease j
    omega


theorem negative (j : Nat) (l : base w≤j) : (clock w).tap j+68<0 := by
  have h := descent w j
  unfold base at l
  unfold cap at h
  omega

theorem aligned (v : Word) (e : label w=label v) (j : Nat) :
    (clock w).tap j=(clock v).tap j := by
  have f := (clock w).change j
  change Rightmost (frame (initial w) (1*2^j)) (initial w) _ at f
  have g : initial w=initial v := by unfold initial;rw [e]
  rw [g] at f
  exact f.unique ((clock v).change j)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
