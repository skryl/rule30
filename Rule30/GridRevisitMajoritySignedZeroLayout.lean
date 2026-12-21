import Rule30.GridRevisitMajoritySignedZeroDigits
import Rule30.GridRevisitMajorityScriptPins

/-!
A literal signed program followed by the two-ray clock. No row
edit, decoding of a count, or bound on the count is needed at the
handoff. The western suffix is arbitrary and independent of all
the signed inputs.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Layout
open RingScan Carry

open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Field.Pair.Trio
open Script (date center port)
open HiddenTile.Fir (view view_run)
open Higher.Shift (behind stage)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def loading (m : Nat) (s : Tape) := reserve (3+14*m) (plate s)
def raw (p : List Op) (u : Input) (s : Tape) := Logic.init (stock p u (loading p.length s))
def arm (p : List Op) (u : Input) (s : Tape) := steps (raw p u s) (12*(3+14*p.length))
def board (p : List Op) (u : Input) (s : Tape) (z : Int) : Row :=
  view (RingScan.row (steps (raw p u s) 8)) (-(z+↑(center p.length)))
def pin (p : List Op) (z : Int) (j : Fin p.length) := z+Script.pin p j
def tick (p : List Op) (j : Nat) := Script.date p.length+12*j
def site (z : Int) (j : Nat) := z+↑(12*j:Nat)-1
def rowAt (p : List Op) (u : Input) (s : Tape) (z : Int) (j : Nat) :=
  Rule30.run (board p u s z) (tick p j)
def total (p : List Op) (u : Input) := value p u 0
def slots (p : List Op) (u : Input) := total p u/2
def flag (p : List Op) (u : Input) := bit (total p u)

variable {p : List Op} {u v : Input} {s : Tape} {z : Int} {j r : Nat} {f : Diagonal.Tape}

theorem east (p : List Op) (u : Input) (s : Tape) (z i : Int)
    (l : z+↑(center p.length)<i) : board p u s z i=false := if_pos (by omega)

theorem input (p : List Op) (u : Input) (s : Tape) (z : Int) (j : Fin p.length) :
    board p u s z (pin p z j)=u j := by
  have h := (Script.locate p j).2
  rw [board,HiddenTile.Fir.view,RingScan.row,pin,if_neg (by omega),raw,Script.map p u u _
      Logic.boot (by decide),(Script.unique p _ _ j.isLt).mpr (by unfold Script.pin;omega)]

theorem fixed (p : List Op) (u v : Input) (s : Tape) (z i : Int)
    (l : ∀j,i≠pin p z j) : board p u s z i=board p v s z i := by
  by_cases e : z+↑(center p.length)<i
  · rw [east _ _ _ _ _ e,east _ _ _ _ _ e]
  rw [board,board,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row,if_neg (by omega),if_neg (by omega),
    raw,raw,Script.map p u v _ Logic.boot (by decide)]
  split
  · rename_i k g
    have h := Script.range p _ _ g
    have d := (Script.unique p _ _ h).mp g
    exact False.elim (l ⟨k,h⟩ (by unfold pin Script.pin;simp only;omega))
  rfl

theorem one (p : List Op) (u : Input) (s : Tape) (z : Int) (j : Fin p.length)
    (a : Bool) (i : Int) :
    board p (fun k => if k=j.val then a else u k) s z i =
      if i=pin p z j then a else board p u s z i := by
  by_cases w : ∃k,i=pin p z k
  · obtain ⟨k,rfl⟩ := w
    rw [input,input]
    simp [pin,Script.distinct,Fin.ext_iff]
  rw [if_neg (fun e => w ⟨j,e⟩)]
  exact fixed _ _ _ _ _ _ (fun k e => w ⟨k,e⟩)

theorem ready (h : Safe p u 0) (s : Tape) :
    Running (arm p u s) (port p.length) (slots p u) (flag p u) ∧
      drop (arm p u s) (port p.length)=plate s := by
  obtain ⟨a,d⟩ := Logic.initRun (stock p u (loading p.length s))
  have g := Signed.execute (p:=p) (c:=3) (k:=0) (n:=72) (by decide) a h d
  have e := Signed.delay (j:=3+14*p.length) g.1 g.2
  rw [loading,reserve,Repeat.packed] at e
  exact e

private theorem tap (p : List Op) (u : Input) (s : Tape) (z : Int)
    (j n : Nat) (i : Int) (e : i=z+↑(center p.length)+↑(tick p j)-↑n) :
    rowAt p u s z j i=steps (arm p u s) (12*j+5) n := by
  have a := congrFun (run_eq (steps (raw p u s) 8) (tick p j)) n
  rw [atTime,Cascade.frame,←steps_add] at a
  rw [rowAt,board,view_run,HiddenTile.Fir.view,arm,←steps_add,
    show 12*(3+14*p.length)+(12*j+5)=8+tick p j by unfold tick Script.date;omega,←a]
  congr 1
  omega

theorem issued (h : Safe p u 0) (s : Tape) (z : Int) (l : j≤slots p u) :
    Contact (rowAt p u s z j) (site z j) (active (slots p u) (flag p u) j) (period s j) := by
  obtain ⟨a,d⟩ := ready h s
  have hn : 2≤port p.length := by unfold Script.port;omega
  have c := header hn a d l
  have q := Script.size p.length
  constructor
  · exact (tap p u s z j (port p.length+1) _ (by unfold site tick;omega)).trans c.high
  · exact (tap p u s z j (port p.length) _ (by unfold site tick;omega)).trans c.side
  · exact (tap p u s z j (port p.length-1) _ (by unfold site tick;omega)).trans c.near
  funext i
  rw [behind,tap p u s z j (port p.length+2+i) _ (by unfold site tick;omega)]
  exact congrFun (count hn a d l) i

theorem first (h : Safe p u 0) (s : Tape) (z : Int) :
    Contact (Rule30.run (board p u s z) (date p.length)) (z-1)
      (decide (0<total p u)) s := by
  have g := issued h s z (Nat.zero_le _)
  have f (n : Nat) : active (n/2) (bit n) 0=decide (0<n) := by
    rw [Bool.eq_iff_iff];simp [active,bit];omega
  rw [slots,flag,f,site] at g
  simpa only [rowAt,tick,period,Twin.train,fillTrace,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero] using g

theorem last (h : Safe p u 0) (s : Tape) (z : Int) :
    Contact (rowAt p u s z (slots p u)) (site z (slots p u)) (flag p u)
      (period s (slots p u)) := by
  have g := issued h s z (Nat.le_refl _)
  rw [active,decide_eq_false (Nat.lt_irrefl _),Bool.false_or] at g
  exact g

theorem terminal (h : Safe p u 0) (z : Int) (l : 3≤r) (c : Bool) :
    let i := slots p u
    let y := Rule30.run (rowAt p u (stage r f) z i) 1
    let q := site z i
    (y (q+1),y (q+2))=(false,flag p u) ∧
      Gate y q (flag p u) (digit i) (digit (i/2)) ∧
      Gate (HiddenTile.Relay.put y (q+2) c) q c (digit i) (digit (i/2)) :=
  (last h _ z).digits l c

end Rule30.Grid.Revisit.Majority.Signed.Zero.Layout
