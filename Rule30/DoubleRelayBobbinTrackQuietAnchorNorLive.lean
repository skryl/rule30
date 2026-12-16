import Rule30.DoubleRelayBobbinTrackQuietAnchorNorMemory

/-! A fixed initial word and three literal single-cell inputs.
Their decoded signal is evaluated at *every* raw gate up to
the chosen depth, using no adjustments to the initial row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open Wave (depth seed law turn)
open Fork (budget due origin extent)


def inputs (x : Row) (k d : Nat) (a b : Bool) :=
  Fork.hit (Fork.hit x (Wave.portA k d) a) (Wave.portB k d) b

theorem toggles (k : Nat) (a b : Bool) (z : Nat) (w : Word) (r s : Bool) :
    inputs (row k w a b z) k w.length r s=row k w (a ^^ r) (b ^^ s) z := by
  rw [inputs,row,row,Wave.portA,Wave.portB,Fork.source,Wave.insert,Wave.insert]
  have n : 16≤depth k := by unfold depth Wave.sweep;omega
  have h : Fork.toggle (Fork.toggle (seed k a b z) (2*depth k-9) r) (2*depth k-2) s=
      seed k (a ^^ r) (b ^^ s) z := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Wave.decoded,Wave.decoded,Wave.data,Wave.data]
    by_cases g : i=2*depth k-9
    · rw [if_neg (by omega),if_pos g,if_pos g,if_neg (by omega),if_neg (by omega),if_pos g]
      exact Bool.xor_false _
    by_cases l : i=2*depth k-2
    · simp only [if_neg (by omega : i≠1),if_neg g,if_pos l,Bool.xor_false]
    simp only [if_neg g,if_neg l,Bool.xor_false]
  rw [h]

def initial (m : Nat) (v : Word) (z : Nat) (a b c : Bool) :=
  let k := level m
  let d := v.length+1
  let blank := row k (false::v) false false z
  Fork.hit (inputs blank k d a b) (portC k d) c

variable (m : Nat) (v : Word) (z : Nat) (a b c : Bool)
local notation "K" => level m
local notation "N" => depth K
local notation "D" => v.length+1
local notation "J" => Wave.meet K D
local notation "Z" => initial m v z a b c
local notation "Y" => row K (c::v) a b z

theorem start :
    Z=Fork.hit (row K (false::v) a b z) (portC K D) c := by
  change Fork.hit (inputs _ _ (List.length (false::v)) _ _) _ _=_
  rw [toggles,Bool.false_xor,Bool.false_xor]

theorem cone (t : Nat) (i : Int) (h : portC K D-2*(m:Int)-1≤i-↑t) :
    run Z t i=run Y t i := by
  rw [start]
  apply light_cone
  intro j f _
  have q := amended m a b z false v c j (by omega)
  rwa [Bool.false_xor] at q

theorem original : Z (portC K D)=c ∧ Z (Wave.portA K D)=a ∧ Z (Wave.portB K D)=b := by
  have q (i : Int) (f : portC K D≤i) : Z i=Y i := cone _ _ _ _ _ _ 0 i (by omega)
  have g := prestored m a b z c v
  rw [q _ (Int.le_refl _),q _ (by unfold portC Wave.portA Fork.source;omega),
    q _ (by unfold portC Wave.portB Fork.source;omega)]
  exact g.2

theorem first_gate :
    run Z N (J-2)=true ∧ run Z N (J-1)=c ∧ run Z N J=law a b ∧
    run Z (N+1) (J-1)=gate c (law a b) := by
  have h (t : Nat) (i : Int) (l : J-2-↑N≤i-↑t) := cone m v z a b c t i (by
    unfold Wave.meet Fork.source at l;unfold portC;omega)
  rw [h N _ (by omega),h N _ (by omega),h N _ (by omega),h (N+1) _ (by omega)]
  exact visit K a b z [] c v

theorem every (u w : Word) (f : u.length≤m) (e : v=u++w) :
    run Z (N+(u.length+1)) (J-↑(u.length+1:Nat))=eval u (gate c (law a b)) := by
  rw [cone m v z a b c _ _ (by unfold Wave.meet Fork.source portC;omega)]
  subst v
  exact read K a b z (c::u) w

theorem terminal (f : v.length≤m) :
    run Z (N+D) (J-↑(D:Nat))=eval v (gate c (law a b)) :=
  every m v z a b c v [] f (List.append_nil v).symm

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
