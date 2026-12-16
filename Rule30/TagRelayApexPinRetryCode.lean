import Rule30.TagRelayApexPinStream

/-! A marked one starts a repeating halt sender. The first four
visits of each frame present a packet. At the fifth visit the same
pin reads out whether the four received operands spell 0110.
The command sequence is fixed, regardless of successes or losses. -/
namespace Rule30.TagRelay.Apex.Pin.Retry
open Serial (Program Edits)

abbrev Packet := Bool × Bool × Bool × Bool

def flag : Packet := (false,true,true,false)
def data (b : Bool) : Packet := (b,false,false,false)
def hit (w : Packet) := decide (w=flag)

def source (b : Bool) : Mark := if b then 1 else 0
def carrier (on : Bool) : Mark := if on then 2 else 0
def active (m : Mark) := m==2
def latch (m : Mark) (a : Bool) := active m || (head m && a)
def body (on armed ok : Bool) : Mark :=
  if on then if ok then 5 else 1 else if armed then 2 else if ok then 4 else 0
def last (on ok : Bool) : Mark :=
  if on then if ok then 6 else 2 else if ok then 4 else 0
def ack (on ok : Bool) : Mark :=
  if on then if ok then 3 else 2 else if ok then 1 else 0

def start (m : Mark) (a : Bool) := body (active m) (head m && a) (!a)
def more (m : Mark) (b : Bool) := body (head m) (m==2) (m.val.testBit 2 && b)
def short (m : Mark) (c : Bool) := last (head m || (m==2)) (m.val.testBit 2 && c)
def finish (m : Mark) (d : Bool) := ack (m.val.testBit 1) (m.val.testBit 2 && !d)
def reset (m : Mark) (_ : Bool) := carrier (m.val.testBit 1)

def relay : Program := fun n =>
  match n%5 with
  | 0 => start
  | 1 => more
  | 2 => short
  | 3 => finish
  | _ => reset

theorem repeats (n : Nat) : relay (n+5)=relay n := by
  unfold relay
  rw [Nat.add_mod_right]

theorem table (m : Mark) (a b c d e : Bool) :
    let u := start m a
    let v := more u b
    let w := short v c
    let y := finish w d
    (head m,head u,head v,head w)=(head m,active m,active m,false) ∧
    y=ack (latch m a) (hit (a,b,c,d)) ∧
    head y=hit (a,b,c,d) ∧
    reset y e=carrier (latch m a) := by decide +revert +kernel

def current (m : Mark) (e : Edits) (n : Nat) := Serial.state relay m e (5*n)
def generated (m : Mark) (e : Edits) (n : Nat) := head (Serial.state relay m e n)
def received (m : Mark) (e : Edits) (n : Nat) := (e n).getD (generated m e n)
def block (v : Nat → Bool) (n : Nat) : Packet :=
  (v (5*n),v (5*n+1),v (5*n+2),v (5*n+3))

private theorem advance (m : Mark) (e : Edits) (n : Nat) :
    Serial.state relay m e (n+1)=relay n (Serial.state relay m e n) (received m e n) := rfl

theorem frame (m : Mark) (e : Edits) (n : Nat) :
    block (generated m e) n=
        (head (current m e n),active (current m e n),active (current m e n),false) ∧
    Serial.state relay m e (5*n+4)=ack (latch (current m e n) (received m e (5*n)))
      (hit (block (received m e) n)) ∧
    generated m e (5*n+4)=hit (block (received m e) n) ∧
    current m e (n+1)=carrier (latch (current m e n) (received m e (5*n))) := by
  have t := table (current m e n) (received m e (5*n)) (received m e (5*n+1))
    (received m e (5*n+2)) (received m e (5*n+3)) (received m e (5*n+4))
  have z : relay (5*n)=start := by rw [relay,show 5*n%5=0 by omega]
  have a : relay (5*n+1)=more := by rw [relay,show (5*n+1)%5=1 by omega]
  have b : relay (5*n+2)=short := by rw [relay,show (5*n+2)%5=2 by omega]
  have c : relay (5*n+3)=finish := by rw [relay,show (5*n+3)%5=3 by omega]
  have d : relay (5*n+4)=reset := by rw [relay,show (5*n+4)%5=4 by omega]
  have s := advance m e (5*n)
  have u := advance m e (5*n+1)
  have v := advance m e (5*n+2)
  have w := advance m e (5*n+3)
  have r := advance m e (5*n+4)
  rw [z] at s
  rw [a,s] at u
  rw [b,u] at v
  rw [c,v] at w
  rw [d,w] at r
  unfold block generated current
  rw [show 5*(n+1)=5*n+5 by omega,r,w,v,u,s]
  exact t

theorem stays (m : Mark) (e : Edits) (n : Nat) :
    current m e (n+1)=current m e 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(frame m e (n+1)).2.2.2,ih,(frame m e 0).2.2.2]
    exact (by decide +kernel : ∀a b : Bool,carrier (latch (carrier a) b)=carrier a) _ _

def fired (b : Bool) (e : Edits) := b && (e 0).getD b

theorem first (b : Bool) (e : Edits) :
    block (generated (source b) e) 0=data b := by
  rw [(frame _ _ _).1]
  change (head (source b),active (source b),active (source b),false)=data b
  decide +revert +kernel

theorem armed (b : Bool) (e : Edits) (n : Nat) :
    current (source b) e (n+1)=carrier (fired b e) := by
  rw [stays,(frame _ _ 0).2.2.2]
  change carrier (latch (source b) ((e 0).getD (head (source b))))=carrier (fired b e)
  unfold fired
  generalize e 0=u
  cases b <;> cases u <;> rfl

/-- All later visits regenerate the packet, even after arbitrary
corruptions of earlier payload bits or their acknowledgment. -/
theorem retry (b : Bool) (e : Edits) (n : Nat) :
    block (generated (source b) e) (n+1)=if fired b e then flag else data false := by
  rw [(frame _ _ _).1,armed]
  cases fired b e <;> rfl

def Erasures (e : Edits) := ∀i,e i≠some true

private theorem erase {e : Edits} (h : Erasures e) (i : Nat) (b : Bool) :
    (e i).getD b=(b && decide (e i=none)) := by
  have q := h i
  cases z : e i with
  | none => simp
  | some c => cases c <;> simp_all

/-- On an erasure channel, both transmitted high sites must survive.
Ordinary data never triggers the receiver. -/
theorem accepts (b : Bool) {e : Edits} (h : Erasures e) (n : Nat) :
    generated (source b) e (5*n+4)=true ↔
      0<n ∧ fired b e=true ∧ e (5*n+1)=none ∧ e (5*n+2)=none := by
  rw [(frame _ _ _).2.2.1,hit,decide_eq_true_eq]
  cases n with
  | zero =>
    have w := first b e
    simp only [block,data,Prod.mk.injEq] at w
    simp [block,received,erase h,w.2.1,flag]
  | succ n =>
    have w := retry b e n
    rw [block] at w
    cases z : fired b e <;> rw [z] at w <;>
      simp only [flag,data,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq] at w <;>
      simp [flag,block,received,erase h,w.1,w.2.1,w.2.2.1,w.2.2.2]

end Rule30.TagRelay.Apex.Pin.Retry
