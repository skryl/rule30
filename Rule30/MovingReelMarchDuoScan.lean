import Rule30.MovingReelMarchDuo
import Rule30.MovingReelMarchEchoRay
import Rule30.WatchRayGuard

/-!
A common 18-tick probe. A case split on one additional cell
proves that fourteen payload bits return after the crossing.
-/
namespace Rule30.MovingReel.March.Duo
open Echo (Has Agree Close)
open Watched (Match)
open Watched.Control (Rail build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across widths agrees)
open ForwardLoom.Braid (view view_run)
open Center.Reverse (word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

def sample (a b c : Bool) := hidden a b + if c then 2^41 else 0

def pad (p : Row) : Rail := fun k=>
  if k<8 then (0xe8:Nat).testBit (7-k) else p (7-k)

def scan (p : Row) : Row := fun j=>
  wire (hidden false false) 18 (pad p) (-1-j).toNat

def model (p : Row) (x : Nat) := view (build (wire x 18 (pad p)) x) 1
def result (p : Row) (x : Nat) := view (build (pad p) (walk x 18)) (-7)

variable {p z : Row} {x : Nat} {a b c : Bool}

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000

theorem enough (a b c : Bool) : 14≤widths 42 (sample a b c) 18 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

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

theorem returned (m : Match x (sample a b c) 42) (p : Row) :
    word (result p x) 0 22=window a b := by
  rw [Center.words_equal (y:=result (fun _=>false) (sample a b c)) (b:=0)
    (fun i l=>by
      rw [result,result,view,view,build,build]
      split
      · rw [pad,pad,if_pos (by omega),if_pos (by omega)]
      have f := enough a b c
      exact agrees m 18 _ (by omega))]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem matchEdge (h : Has z (stored a b)) :
    ∃c,Match (word z 0 50) (sample a b c) 42 := by
  have e : word z 0 41=hidden a b := h
  have f : ∃c,word z 0 42=sample a b c := by
    rcases extend z 0 41 with l|l
    · exact ⟨false,by rw [l,e];rfl⟩
    exact ⟨true,by rw [l,e];rfl⟩
  obtain ⟨d,g⟩ := f
  refine ⟨d,?_⟩
  intro i l
  rw [←g,Center.word_bit _ _ l,Center.word_bit _ _ (by omega)]

theorem capture (w : Echo.West z (scan p)) (h : Has z (stored a b)) :
    Echo.West (view (run z 18) 10) p ∧ Has (view (run z 18) 10) (reply a b) := by
  obtain ⟨c,m⟩ := matchEdge h
  let y := word z 0 50
  have pre (j : Int) (l : j<50) : z j=model p y j := by
    by_cases d : j<0
    · rw [w _ d,scan,model,view,build,if_pos (by omega),aligned m,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega]
    unfold y
    rw [Center.word_bit _ _ (by omega),show (0:Int)+↑j.toNat=j by omega]
  have post (j : Int) (l : j<22) : view (run z 18) 10 j=result p y j := by
    rw [view,light_cone (y:=model p y) (fun i _ g=>pre i (by omega)),model,view_run,
      view,result,view,←across,Diagonal.Packets.Ground.right,
      show (1:Int)+(10+j)= -7+j+↑(18:Nat) by omega]
  constructor
  · intro j l
    rw [post _ (by omega),result,view,build,if_pos (by omega),pad,if_neg (by omega),
      show (7:Int)-↑(-(-7+j)).toNat=j by omega]
  change word (view (run z 18) 10) 0 22=window a b
  rw [Center.words_equal (y:=result p y) (b:=0) (fun i g=>post _ (by omega))]
  exact returned m p

theorem close {r s : Row} {k : Nat} (a : Agree r s k) : Agree (scan r) (scan s) (k+8) := by
  have h : Close (pad r) (pad s) (k+8) := by
    intro i l
    rw [pad,pad]
    split
    · rfl
    exact a _ (by omega) (by omega)
  intro j l g
  exact Echo.wireClose h _ _ _ (by omega)

end Rule30.MovingReel.March.Duo
