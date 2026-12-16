import Rule30.CouplerBadgeHeader

/-! A Flare clock with any literal raw table, followed by
the independently encoded input. The table reader receives
its ordinary length and reads every physical site in order. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)

variable (P : Word)

def ref := Queue.Flare.Focus.rawOrigin P
def yard : Row := fun i =>
  if i< -1 then bit (66+(i+1)) else if i= -1 then false else (ref P).x i

theorem openPin : live (yard P) (-1) := by
  constructor
  · intro i h
    rw [yard,if_pos h,show i-(-1)=i+1 by omega]
  rfl

theorem header (i : Int) (h : 0≤i) : yard P i=(ref P).x i := by
  rw [yard,if_neg (by omega),if_neg (by omega)]

def clock : Clock where
  x := yard P
  d := 0
  P := (ref P).P
  E := 0
  H := by
    intro i l
    rw [Ruler.same (header P) _ i l,header _ _ l]
    exact (ref P).H i l
  B j := (-Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf P+j))).toNat
  L j := by
    have h : Base (yard P) (-20) 47 := by
      intro i hi
      rw [(openPin P).1 _ (by omega)]
      congr 1;omega
    have l := Queue.Flare.interior (-20) (2^(Queue.Flare.Focus.orderOf P+j))
    rw [ref,Queue.Flare.Focus.power,←Nat.pow_add,
      show (0:Int)-↑(-Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf P+j))).toNat=
        Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf P+j)) by omega]
    exact h.changed _

theorem literal : (clock P).table P.length (clock P).x=P := by
  apply Eq.trans _ (Queue.Flare.Focus.read P)
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  exact Ruler.same (header P) _ _ (by change (0:Int)≤0+1+_;omega)

theorem far (j : Nat) : (clock P).tap j+↑j<0 := by
  induction j with
  | zero =>
    have v := ((clock P).change 0).1
    have z : (clock P).tap 0<0 := by
      apply Classical.byContradiction
      intro a
      exact v ((clock P).fixed _ _ (Int.le_of_not_gt a))
    omega
  | succ j ih => have h := (clock P).decrease j;omega

theorem slope (j r : Nat) : (clock P).tap (j+r)+↑r≤(clock P).tap j := by
  induction r with
  | zero => simp
  | succ r ih => have h := (clock P).decrease (j+r);rw [←Nat.add_assoc];omega


def panel (p : CTS.Program) (u : Word) := packet (raw p) u

theorem loaded (p : CTS.Program) (u : Word) : (clock (panel p u)).Loaded p := by
  have e : (raw p).length≤(panel p u).length := by simp [panel,packet]
  rw [Clock.Loaded,Seal.byLength _ _ _ _ e,literal,panel,packet,List.take_left]

theorem named (p : CTS.Program) (u : Word) :
    At (yard (panel p u)) (endAt (panel p u)) u 1 := preserved _ _ (header _)

end Rule30.Coupler.Badge
