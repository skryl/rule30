import Rule30.GridRevisitMajoritySignedZeroControl
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialBits

/-!
The outgoing trace after the live comparison has period 24 while
two whole slots remain. Two distinct words act on the western tape.
The last two slots are included, even for an even count.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Crystal
open Layout (slots flag total)
open Script (port)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def wave (a : Bool) := digits (if a then "220202121212012121202021" else "212122021202021201212121")

def source (a : Bool) : Dial.Source :=
  ⟨(wave a).reverse,by exact ⟨(wave a).reverse.take 23,by cases a <;> rfl⟩⟩

def head (a : Bool) := if a then 4 else 5
def arm (p : List Op) (u : Input) (a v : Bool) :=
  steps (seed p u a v) (8+turnTime p 0)

variable {p : List Op} {u : Input} {a v b d : Bool} {s x y : Tape} {n i j : Nat}

theorem size (a : Bool) : (source a).word.length=24 := by cases a <;> rfl

theorem clock (a b : Bool) :
    Piece ((advance true).reverse ++ (advance b).reverse) (wave a) 3 (head a) := by
  apply piece (l:=1) <;> cases a <;> cases b <;> decide +kernel

theorem double (e : Running x n (1+(1+i)) b) :
    Future (steps x 6) n ((advance true).reverse ++ (advance (active i b 0)).reverse) := by
  have g := more e
  rw [active,decide_eq_true (show 0<1+i by omega),Bool.true_or] at g
  apply g.join
  rw [show (advance true).reverse.length=12 from rfl,←steps_add,
    show 6+12=12*1+6 from rfl,steps_add]
  exact more e.delay

theorem block (hn : 2≤n) (g : Window x n 4 (pre a false d).testBit)
    (e : Running x n i b) (l : 2*(j+1)≤i) :
    trace (steps (steps x (6+24*j)) 24) (n+3) 24=(source a).word := by
  have z := arrive g e (show 2*j≤i by omega)
  rw [show 12*(2*j)+6=6+24*j by omega,active,decide_eq_true (show 2*j<i by omega),
    Bool.true_or,show digit (2*j)=false by simp [digit]] at z
  have r : Window (steps x (6+24*j)) n 3 (head a).testBit := by
    intro k h
    rw [z _ (by omega)]
    exact (by decide +kernel : ∀a d : Bool, ∀k : Fin 3,
      (state a true false d).testBit k.val=(head a).testBit k.val) _ _ ⟨k,h⟩
  rw [show i=2*j+(1+(1+(i-2*(j+1)))) by omega] at e
  have f := double (e.delay (i:=2*j))
  rw [←steps_add,show 12*(2*j)+6=6+24*j by omega] at f
  have t := clock a _ hn f r
  rw [Future,show (wave a).length=24 by cases a <;> rfl] at t
  exact t

theorem trained (h : Safe p u 0) (a v : Bool) (l : 2*(j+1)≤slots p u) :
    trace (steps (steps (arm p u a v) (24*j)) 24) (port p.length+3) 24=(source a).word := by
  obtain ⟨r,f⟩ := safe h a v
  have z := block (by unfold Script.port;omega) (load f r.pulses.split.1) r.delay l
  rw [arm,←steps_add _ _ (24*j),show 8+turnTime p 0+24*j=12*(3+14*p.length)+(6+24*j) by
    unfold turnTime Script.date;omega,steps_add _ _ (6+24*j)]
  exact z

theorem same (l : ∀k<n,x k=y k) (t : Nat) : trace x n t=trace y n t :=
  (Profile.launch l t).trans (Profile.launch (x:=y) (y:=y) (n:=n) (fun _ _=>rfl) t).symm

theorem count (h : Safe p u 0) (q : ∀k<port p.length+3,x k=arm p u a v k)
    (l : 2*j≤slots p u) : drop (steps x (24*j)) (port p.length+3)=
      Dial.applyAt (source a) j (drop x (port p.length+3)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g := same (Machine.Fixed.tickSame (Machine.Fixed.tickSame q (24*j)) 24) 24
    rw [trained h a v l] at g
    rw [Nat.mul_succ,steps_add,Repeat.before _ _ 24,g,ih (by omega),Nat.add_comm j 1,Dial.shift]
    simp only [Dial.applyAt,Dial.route,Twin.train,List.append_nil]

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
