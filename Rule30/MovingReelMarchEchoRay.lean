import Rule30.MovingReelMarchEchoBook
import Rule30.WatchRayHead
import Rule30.Locality

/-!
The 91-tick scan uses the same western rail on both stored values.
It returns an entire 96-cell word to the next round. Only the first
255 cells of the eastern payload were assumed known.
-/
namespace Rule30.MovingReel.March.Echo
open Watched.Control (Rail build pairs)
open Watched.Control.Motion.Vault.Ray (wire slide walk readout across)
open ForwardLoom.Braid (view view_run)
open Center.Reverse (word)

def pad (p : Row) : Rail := fun k=>
  if k<23 then (0x3a1:Nat).testBit (22-k) else p (22-k)

def probe (p : Row) : Row := fun j=>
  wire (archive false).value 91 (pad p) (-1-j).toNat

def model (p : Row) (b : Bool) :=
  view (build (wire (archive b).value 91 (pad p)) (archive b).value) 1

def reply (p : Row) (b : Bool) :=
  view (build (pad p) (walk (archive b).value 91)) (-22)

set_option maxRecDepth 6000
set_option maxHeartbeats 5600000

theorem shared (b : Bool) (p : Row) :
    wire (archive false).value 91 (pad p)=wire (archive b).value 91 (pad p) := by
  apply Watched.Control.Motion.Vault.Ray.common
  have e : (List.range 91).all (fun i=>
      readout (archive false).value i == readout (archive b).value i)=true := by
    cases b <;> decide +kernel
  intro i l
  exact eq_of_beq (List.all_eq_true.mp e i (List.mem_range.mpr l))

theorem payload (p : Row) (b : Bool) : Has (reply p b) (incoming true b) := by
  rw [Has,show (incoming true b).width=96 by cases b <;> rfl]
  rw [Center.words_equal (y:=reply (fun _=>false) b) (b:=0) (fun i _=>by
    rw [reply,reply,view,view,build,build]
    split
    · rw [pad,pad,if_pos (by omega),if_pos (by omega)]
    rfl)]
  cases b <;> decide +kernel

variable {z p x y : Row} {b : Bool} {k : Nat}

theorem receive (w : West z (probe p)) (h : Has z (archive b)) :
    West (view (run z 91) 68) p ∧ Has (view (run z 91) 68) (incoming true b) := by
  have pre (j : Int) (l : j<255) : z j=model p b j := by
    by_cases d : j<0
    · rw [w _ d,probe,model,view,build,if_pos (by omega),shared b,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega,
      ←show word z 0 (archive b).width=(archive b).value from h,
      Center.word_bit _ _ (by rw [show (archive b).width=255 by cases b <;> rfl];omega),
      show (0:Int)+↑j.toNat=j by omega]
  have post (j : Int) (l : j<96) : view (run z 91) 68 j=reply p b j := by
    rw [view,light_cone (y:=model p b) (fun i _ g=>pre i (by omega)),model,view_run,
      view,reply,view,←across,Diagonal.Packets.Ground.right,
      show (1:Int)+(68+j)= -22+j+↑(91:Nat) by omega]
  constructor
  · intro j l
    rw [post _ (by omega),reply,view,build,if_pos (by omega),pad,if_neg (by omega),
      show (22:Int)-↑(-(-22+j)).toNat=j by omega]
  rw [Has,Center.words_equal (y:=reply p b) (b:=0)
    (fun i g=>post _ (by rw [show (incoming true b).width=96 by cases b <;> rfl] at g;omega))]
  exact payload p b

def Close (p q : Rail) (k : Nat) := ∀i<k,p i=q i

theorem slideClose {p q : Rail} (h : Close p q k) (x : Nat) : Close (slide p x) (slide q x) k := by
  have e (i : Nat) (l : i≤k) :
      pairs p (x.testBit 0,x.testBit 1) i=pairs q (x.testBit 0,x.testBit 1) i := by
    induction i with
    | zero => rw [pairs,pairs]
    | succ i ih => rw [pairs,pairs,h _ (by omega),ih (by omega)]
  intro i l
  rw [slide,slide,e _ (by omega)]

theorem wireClose {p q : Rail} (h : Close p q k) (x t : Nat) :
    Close (wire x t p) (wire x t q) k := by
  induction t generalizing p q with
  | zero => exact h
  | succ t ih => rw [wire,wire];exact ih (slideClose h _)

theorem probeClose (a : Agree x y k) : Agree (probe x) (probe y) (k+23) := by
  have h : Close (pad x) (pad y) (k+23) := by
    intro i l
    rw [pad,pad]
    split
    · rfl
    exact a _ (by omega) (by omega)
  intro j l g
  exact wireClose h _ _ _ (by omega)

end Rule30.MovingReel.March.Echo
