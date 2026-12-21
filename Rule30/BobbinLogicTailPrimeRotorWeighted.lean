import Rule30.BobbinLogicTailPrimeRotorTable
import Rule30.SelectorWeightedTimer

/-!
A finite row with one literal per input and a fixed spatial receiver.
Each positive literal adds its unsigned weight. The first scheduled
low identifies the sum, and all 16 truth tables appear in the same
25-cell interval on that tick.
-/
namespace Rule30.Selector.Weighted.Receiver
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open Field.Pair.Prime.Rotor (entrance feed)
open Field.Pair.Prime.Rotor.Table (timing output)

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option Elab.async false

variable {w : List Nat} {a : Tape} {m j : Nat}

def times (w : List Nat) := w.map (5 * ·)
def supply := fast true (reserve 10 entrance)
def installed (w : List Nat) (a : Tape) := seed (times w) a supply
def wall (w : List Nat) := ray (times w)+178
def delay (w : List Nat) := date (times w)+120
def edge (w : List Nat) := wall w+29543+168*w.sum
def basepoint (w : List Nat) : Int := ↑(delay w)-↑(wall w)
def raw (w : List Nat) (a : Tape) : Tape :=
  fun j => if j≤edge w then installed w a j else false
def board (w : List Nat) (a : Tape) : Row :=
  fun p => RingScan.row (raw w a) (p+basepoint w)
def input (w : List Nat) (i : Nat) : Int := site (times w) i-basepoint w
def whenAt (w : List Nat) (i : Nat) := delay w+18576+168*i

theorem stretch (w : List Nat) (a : Tape) : total (times w) a=5*total w a := by
  unfold times
  induction w generalizing a with
  | nil => simp [total]
  | cons m w ih =>
    rw [List.map_cons,total,total,ih,Nat.mul_add,Nat.mul_assoc]

theorem memory (w : List Nat) (a : Tape) :
    Running (steps (installed w a) (delay w)) (wall w) (5*total w a) false ∧
    drop (steps (installed w a) (delay w)) (wall w)=entrance := by
  obtain ⟨h,d⟩ := port (times w) a supply
  unfold supply at d
  obtain ⟨f,u⟩ := run_fast (by unfold ray;omega) h d
  rw [stretch,Nat.add_comm (5*total w a)] at f
  unfold installed delay wall
  rw [steps_add]
  refine ⟨f.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=_ from f.pulses.split.1,u,reserve,stack,Repeat.packed]

theorem shifted (w : List Nat) (a : Tape) (t : Nat) (p : Int) :
    Rule30.run (board w a) t p=
      Rule30.run (RingScan.row (raw w a)) t (p+basepoint w) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

private theorem same (w : List Nat) (a : Tape) (t : Nat) (l : j≤edge w) :
    steps (installed w a) t j=steps (raw w a) t j :=
  Machine.Fixed.tickSame (n:=edge w+1) (fun r e => (if_pos (by omega)).symm) t j (by omega)

theorem physical (w : List Nat) (a : Tape) (t : Nat) (p : Int) (l : j≤edge w)
    (e : p+basepoint w=↑t-↑j) :
    Rule30.run (board w a) t p=steps (installed w a) t j := by
  rw [shifted,e,same _ _ t l]
  exact Machine.ordinary _ _ _

theorem first (a : Tape) (l : m≤total w a) :
    Rule30.run (board w a) (whenAt w m) (-10967)=decide (m<total w a) := by
  obtain ⟨h,d⟩ := memory w a
  have g := timing (feed (by unfold wall;omega) h d) l
  rw [←steps_add,←steps_add] at g
  have z := Timer.limited w a
  rw [physical (j:=wall w+27524+(2019+168*m)) _ _ _ _ (by unfold edge;omega)
        (by unfold whenAt basepoint;omega),whenAt,
      show delay w+18576+168*m=delay w+(17268+(1308+168*m)) by omega]
  exact g

theorem read (w : List Nat) (a : Tape) (f : Fin 16) :
    Rule30.run (board w a) (whenAt w (total w a)) (-8948-↑(Pair.Prime.Rotor.Table.pin f))=
      f.val.testBit (total w a%4) := by
  obtain ⟨h,d⟩ := memory w a
  have g := output (feed (by unfold wall;omega) h d) f
  rw [←steps_add,←steps_add] at g
  have z := Timer.limited w a
  have b := Pair.Prime.Rotor.Table.inside f
  rw [physical (j:=wall w+27524+(168*total w a+Pair.Prime.Rotor.Table.pin f)) _ _ _ _ (by unfold edge;omega)
        (by unfold whenAt basepoint;omega),whenAt,
      show delay w+18576+168*total w a=delay w+(17268+(1308+168*total w a)) by omega]
  exact g

theorem outside (w : List Nat) (a : Tape) (p : Int)
    (l : p < -↑(edge w)-basepoint w ∨ -basepoint w<p) :
    board w a p=false := by
  rw [board,RingScan.row,raw]
  split
  · rfl
  exact if_neg (by omega)

private theorem literal (w : List Nat) (p : Int) :
    Wire (wire (times w) p) (fun a => RingScan.row (installed w a) p) := by
  unfold wire installed RingScan.row seed
  by_cases e : p>0
  · simp only [if_pos e,if_neg (show ¬p≤ -168 by omega)]
    exact constant _
  simp only [if_neg e]
  by_cases l : p≤ -168
  · simp only [if_pos l]
    generalize hx : (-p).toNat=n
    obtain ⟨r,q⟩ := Nat.exists_eq_add_of_le (show 168≤n by omega)
    rw [q,show 168+r-168=r by omega]
    have draw (t : Tape) : steps (pad t) 8 (168+r)=image t r :=
      congrFun (display t) r
    simp only [draw]
    exact drawLine _ _ _
  rw [if_neg l]
  exact fun _ _ => header _ _ (by omega)

theorem wiring (w : List Nat) (p : Int) :
    Wire (wire (times w) (p+basepoint w)) (fun a => board w a p) := by
  by_cases l : -↑(edge w)≤p+basepoint w
  · have h (a : Tape) : board w a p=RingScan.row (installed w a) (p+basepoint w) := by
      rw [board,RingScan.row,RingScan.row,raw]
      split
      · rfl
      exact if_pos (by omega)
    simp only [h]
    exact literal w _
  have z : wire (times w) (p+basepoint w)=none := by
    cases c : wire (times w) (p+basepoint w) with
    | none => rfl
    | some i =>
      obtain ⟨a,b⟩ := wire_eq.mp c
      have u := contained (times w) a
      unfold cut at u
      unfold edge wall at l
      omega
  rw [z]
  exact fun a b => (outside _ a _ (.inl (by omega))).trans (outside _ b _ (.inl (by omega))).symm

theorem assigned (w : List Nat) (p : Int) :
    wire (times w) (p+basepoint w)=some j ↔ j<w.length ∧ p=input w j := by
  rw [wire_eq,input]
  simp only [times,List.length_map];omega

theorem bit (a : Tape) (h : j<w.length) : board w a (input w j)=a j := by
  have e := wiring w (input w j)
  rw [(assigned _ _).mpr (And.intro h rfl)] at e
  exact e a

theorem costs (w : List Nat) :
    edge w = 30121+534*w.length+928*w.sum ∧
    whenAt w w.sum = 18940+360*w.length+648*w.sum := by
  have a : (times w).sum=5*w.sum := by
    unfold times
    induction w with
    | nil => rfl
    | cons z w ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  have v := schedule (times w)
  rw [a,show (times w).length=w.length by simp [times]] at v
  unfold cut ticks at v
  unfold edge wall whenAt delay
  omega

end Rule30.Selector.Weighted.Receiver
