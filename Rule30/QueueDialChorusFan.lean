import Rule30.QueueDialChorusWindow

/-! Generate an arbitrary mixed train. Every true token doubles. Every false token remains single. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

def squash (f : Bool → Word) : Word → Word
  | [] => []
  | b::w => f b++squash f w

theorem join (f : Bool → Word) (u v : Word) :
    squash f (u++v)=squash f u++squash f v := by
  induction u with
  | nil => simp [squash]
  | cons b u ih => simp [squash,ih,List.append_assoc]

def token (b : Bool) := if b then mark else idle
def stock := squash Collision.input
def train := squash token
def fan (r : Nat) := squash (fun b => if b then List.replicate (2^r) true else [false])
def seen (w : Word) := decide (true∈w)
def zeros (w : Word) := w.count false
def ones (w : Word) := w.count true
def now (w : Word) := Flare.Focus.Path.state machine (stock w)
def paid (w : Word) (r : Nat) := (r+1)*zeros w+2^r*ones w

theorem quantity (w : Word) : ones w+zeros w=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold ones zeros at *
    cases b <;> simp [List.count_cons] <;> omega

theorem fanSize (w : Word) (r : Nat) :
    (fan r w).length=zeros w+2^r*ones w := by
  induction w with
  | nil => simp [ones,zeros,fan,squash]
  | cons b w ih =>
    unfold ones zeros fan at *
    cases b <;> simp [squash,List.count_cons,ih,Nat.mul_succ] <;> omega

theorem zero (w : Word) : fan 0 w=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold fan at *
    cases b <;> rw [squash,ih] <;> rfl

private theorem doubled (m : Nat) :
    fan 1 (List.replicate m true)=List.replicate (m*2) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold fan at *
    rw [List.replicate_succ (n:=m),squash,ih,Nat.succ_mul,List.replicate_succ (n:=m*2+1),List.replicate_succ (n:=m*2)]
    rfl

theorem next (w : Word) (r : Nat) : fan 1 (fan r w)=fan (r+1) w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · change false::fan 1 (fan r w)=false::fan (r+1) w
      rw [ih]
    change fan 1 (List.replicate (2^r) true++fan r w)=List.replicate (2^(r+1)) true++fan (r+1) w
    rw [show fan 1 (List.replicate (2^r) true++fan r w)=
        fan 1 (List.replicate (2^r) true)++fan 1 (fan r w) by exact join ..,
      doubled,ih,Nat.pow_succ]

private theorem readStock (b : Bool) (v : Word) :
    Siren.after (root (Collision.input b++v)) 4=root (v++token b) := by
  cases b <;> simp [Siren.after,root,Collision.input,token,mark,idle,iterateSource,
    CTS.next,CTS.initial,machine] <;> decide

theorem load (w v : Word) :
    Siren.after (root (stock w++v)) (4*w.length)=root (v++train w) := by
  induction w generalizing v with
  | nil => simp [stock,train,squash,Siren.after,iterateSource]
  | cons b w ih =>
    change Siren.after (root ((Collision.input b++stock w)++v)) _=root (v++(token b++train w))
    rw [List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm,Siren.add,readStock,
      List.append_assoc,ih,List.append_assoc]

theorem grow (w v : Word) :
    Siren.after (root (train w++v)) (4*w.length)=root (v++train (fan 1 w)) := by
  induction w generalizing v with
  | nil => simp [train,fan,squash,Siren.after,iterateSource]
  | cons b w ih =>
    change Siren.after (root ((token b++train w)++v)) _=_
    rw [List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm,Siren.add]
    cases b
    · rw [show token false=Collision.input false from rfl,readStock,List.append_assoc,ih,List.append_assoc]
      rfl
    rw [show token true=mark from rfl,Collision.copy,List.append_assoc,List.append_assoc,ih,
      List.append_assoc,List.append_assoc]
    rfl

theorem more (w : Word) (i j : Nat) :
    now w (i+j)=Siren.after (now w i) j := plus _ _ _

theorem generation (w : Word) (r : Nat) :
    now w (4*paid w r)=root (train (fan r w)) := by
  induction r with
  | zero =>
    have h : paid w 0=w.length := by simp [paid,←quantity w,Nat.add_comm]
    rw [h,zero]
    simpa [now,Flare.Focus.Path.state,root,Siren.after] using load w []
  | succ r ih =>
    have h : paid w (r+1)=paid w r+(fan r w).length := by
      rw [paid,paid,fanSize,Nat.succ_mul,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add];omega
    rw [h,Nat.mul_add,more,ih,←next]
    simpa using grow (fan r w) []

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
