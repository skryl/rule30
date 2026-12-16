import Rule30.MarchSwitch

namespace Rule30.MovingReel.March.Switch
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (hidden live stored window)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! Move the origin so the second recovered bit enters the high
position of a March command. The common wire only supplies the
earlier positions. -/

open Watched (Match)
open Watched.Control (Rail build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across widths agrees)
open Duo (sample enough matchEdge)

def pad (p : Row) : Rail := fun k=>p (-3-k)

def scan (p : Row) : Row := fun j=>
  wire (hidden false false) 18 (pad p) (-1-j).toNat

def model (p : Row) (x : Nat) := view (build (wire x 18 (pad p)) x) 1
def result (p : Row) (x : Nat) := view (build (pad p) (walk x 18)) 3

variable {x : Nat}

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000

theorem aligned (m : Match x (sample a b c) 42) (p : Row) :
    wire (hidden false false) 18 (pad p)=wire x 18 (pad p) := by
  have e : (List.range 18).all (fun i=>
      readout (hidden false false) i == readout (sample a b c) i)=true := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  apply Watched.Control.Motion.Vault.Ray.common
  intro i l
  rw [Watched.Control.Motion.Vault.Ray.history m
    (Nat.le_trans (by decide : 2≤14) (enough a b c)) i (by omega)]
  exact eq_of_beq (List.all_eq_true.mp e i (List.mem_range.mpr l))

theorem incoming (m : Match x (sample a b c) 42) (p : Row) :
    word (result p x) (-2) 14=window a b / 256 := by
  rw [Center.words_equal (y:=result (fun _=>false) (sample a b c)) (b:= -2)
    (fun i l=>by
      rw [result,result,view,view,build,build,if_neg (by omega),if_neg (by omega)]
      have f := enough a b c
      exact agrees m 18 _ (by omega))]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem advance (w : Echo.West z (scan p)) (h : Has z (stored a b)) :
    (∀j< -2,view (run z 18) 20 j=p j) ∧
    word (view (run z 18) 20) (-2) 14=window a b / 256 := by
  obtain ⟨c,m⟩ := matchEdge h
  let y := word z 0 50
  have pre (j : Int) (l : j<50) : z j=model p y j := by
    by_cases d : j<0
    · rw [w _ d,scan,model,view,build,if_pos (by omega),aligned m,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega]
    unfold y
    rw [Center.word_bit _ _ (by omega),show (0:Int)+↑j.toNat=j by omega]
  have post (j : Int) (l : j<12) : view (run z 18) 20 j=result p y j := by
    rw [view,light_cone (y:=model p y) (fun i _ g=>pre i (by omega)),model,view_run,
      view,result,view,←across,Diagonal.Packets.Ground.right,
      show (1:Int)+(20+j)=3+j+↑(18:Nat) by omega]
  constructor
  · intro j l
    rw [post _ (by omega),result,view,build,if_pos (by omega),pad,
      show (-3:Int)-↑(-(3+j)).toNat=j by omega]
  rw [Center.words_equal (y:=result p y) (b:= -2) (fun i g=>post _ (by omega))]
  exact incoming m p

theorem narrow (h : Agree p q (n+2)) : Agree (scan p) (scan q) n := by
  have e : Echo.Close (pad p) (pad q) n := fun _ l=>h _ (by omega) (by omega)
  intro j l g
  exact Echo.wireClose e _ _ _ (by omega)

end Rule30.MovingReel.March.Switch
