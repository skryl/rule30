import Rule30.MovingReelMarchTripleGate

/-!
A common rightward scan with a variable number of pad cells.
A finite certificate checks agreement up to the scan time and
the width returned under arbitrary eastern continuations.
-/
namespace Rule30.MovingReel.March.Ray
open Echo (Has Segment Agree Close)
open Watched (Match)
open Watched.Control (Rail build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across widths agrees)
open ForwardLoom.Braid (view view_run)
open Center.Reverse (word)

structure Scan where
  ticks : Nat
  count : Nat
  low : Nat
  base : Nat

def pad (s : Scan) (p : Row) : Rail := fun i=>
  if i<s.count then s.low.testBit (s.count-1-i) else p ((s.count:Int)-1-i)

def line (s : Scan) (p : Row) : Row := fun j=>
  wire s.base s.ticks (pad s p) (-1-j).toNat

def model (s : Scan) (p : Row) (x : Nat) := view (build (wire x s.ticks (pad s p)) x) 1
def reply (s : Scan) (p : Row) (x : Nat) := view (build (pad s p) (walk x s.ticks)) (1-s.count)
def after (z : Row) (s : Scan) := view (run z s.ticks) ((s.ticks:Int)-s.count)

def valid (s : Scan) (u v : Segment) : Bool :=
  let n := widths u.width u.value s.ticks
  decide (2≤n) && decide (v.width≤s.count+n) &&
    (List.range s.ticks).all (fun i=>readout s.base i == readout u.value i) &&
    word (reply s (fun _=>false) u.value) 0 v.width == v.value

variable {s : Scan} {p z : Row} {x : Nat} {u v : Segment}

theorem aligned (e : valid s u v=true) (m : Match x u.value u.width) (p : Row) :
    wire s.base s.ticks (pad s p)=wire x s.ticks (pad s p) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
  apply Watched.Control.Motion.Vault.Ray.common
  intro i l
  rw [Watched.Control.Motion.Vault.Ray.history m e.1.1.1 i (by omega)]
  exact eq_of_beq (List.all_eq_true.mp e.1.2 i (List.mem_range.mpr l))

theorem returned (e : valid s u v=true) (m : Match x u.value u.width) (p : Row) :
    Has (reply s p x) v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
  have d := e.1.1.2
  rw [Has,Center.words_equal (y:=reply s (fun _=>false) u.value) (b:=0)
    (fun i l=>by
      rw [reply,reply,view,view,build,build]
      split
      · rw [pad,pad,if_pos (by omega),if_pos (by omega)]
      exact agrees m s.ticks _ (by omega))]
  exact eq_of_beq e.2

theorem cross (e : valid s u v=true) (w : Echo.West z (line s p)) (h : Has z u) :
    Echo.West (after z s) p ∧ Has (after z s) v := by
  let k := u.width+2*s.ticks+v.width
  let y := word z 0 k
  have m : Match y u.value u.width := by
    intro i l
    unfold y
    rw [←show word z 0 u.width=u.value from h,Center.word_bit _ _ (by unfold k;omega),
      Center.word_bit _ _ (by omega)]
  have pre (j : Int) (l : j<k) : z j=model s p y j := by
    by_cases d : j<0
    · rw [w _ d,line,model,view,build,if_pos (by omega),aligned e m,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega]
    unfold y
    rw [Center.word_bit _ _ (by omega),show (0:Int)+↑j.toNat=j by omega]
  have post (j : Int) (l : j<v.width) : after z s j=reply s p y j := by
    rw [after,view,light_cone (y:=model s p y) (fun i _ g=>pre i (by unfold k;omega)),
      model,view_run,view,reply,view,←across,Diagonal.Packets.Ground.right,
      show (1:Int)+(↑s.ticks-↑s.count+j)=1-↑s.count+j+↑s.ticks by omega]
  constructor
  · intro j l
    rw [post _ (by omega),reply,view,build,if_pos (by omega),pad,if_neg (by omega),
      show (s.count:Int)-1-↑(-(1-↑s.count+j)).toNat=j by omega]
  rw [Has,Center.words_equal (y:=reply s p y) (b:=0) (fun i g=>post _ (by omega))]
  exact returned e m p

theorem close {r t : Row} {k : Nat} (a : Agree r t k) (s : Scan) :
    Agree (line s r) (line s t) (k+s.count) := by
  have h : Close (pad s r) (pad s t) (k+s.count) := by
    intro i l
    rw [pad,pad]
    split
    · rfl
    exact a _ (by omega) (by omega)
  intro j l g
  exact Echo.wireClose h _ _ _ (by omega)

end Rule30.MovingReel.March.Ray
