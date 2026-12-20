import Rule30.TrackSpoolEdge
import Rule30.TrackSpoolSecond

/-! A token alphabet at the first unsupported cold count.
False contributes a single zero in the residue. True contributes
four ones. Place all remaining cold sites in a padding suffix,
whose size depends only on the number of true tokens. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def token (b : Bool) : Word := if b then [false,true,false,false,false] else [true]
def value (b : Bool) : Word := if b then Lanes.ones 4 else [false]
def span (m : Nat) (b : Bool) : Word := if b then letters (4*m) else [false]
def print (m : Nat) (b : Bool) : Word := if b then marker m else Choice.zeros (4*m)
def form (m : Nat) (ys : Word) :=
  false::(ys.flatMap token ++ Choice.zeros ((m-2*ys.count true)*2))
def raw (m : Nat) (ys : Word) :=
  ys.flatMap (print m) ++ Choice.zeros (m-2*ys.count true)
def quarter (d : Nat) := 2^(2*d-1)
def encode (d : Nat) := form (quarter d)
def emit (b : Bool) : Word := if b then letters 8 else [false]
def stream (ys : Word) := ys.flatMap emit

variable {m a d : Nat} {ys : Word}

theorem single (m : Nat) (b : Bool) :
    machine.walk true false ((token b).flatMap (span m))=(false,print m b) := by
  cases b
  · simp only [token,List.flatMap_cons,List.flatMap_nil,List.append_nil,span,print,
      Bool.false_eq_true,↓reduceIte]
    exact Choice.lower _
  change machine.walk true false ([false]++(letters (4*m)++[false,false,false]))=_
  rw [Weave.Machine.append,show machine.walk true false [false]=(true,[false]) from rfl]
  dsimp only
  rw [Weave.Machine.append,active,show 4*m*2=8*m by omega]
  rfl

theorem sequence (m : Nat) (ys : Word) :
    machine.walk true false ((ys.flatMap token).flatMap (span m))=
      (false,ys.flatMap (print m)) := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    rw [List.flatMap_cons,List.flatMap_append,Weave.Machine.append,single]
    dsimp only
    rw [ih];rfl

theorem pad (m n : Nat) : (Choice.zeros n).flatMap (span m)=Choice.zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show Choice.zeros (n+1)=false::Choice.zeros n from rfl,List.flatMap_cons,ih];rfl

theorem first (m : Nat) (ys : Word) :
    machine.turn (true,(form m ys).flatMap (span m))=(false,raw m ys) := by
  change machine.walk true true ([false]++((ys.flatMap token ++
    Choice.zeros ((m-2*ys.count true)*2)).flatMap (span m)))=_
  rw [Weave.Machine.append,show machine.walk true true [false]=(false,[]) from rfl]
  dsimp only
  rw [List.flatMap_append,Weave.Machine.append,sequence,pad]
  dsimp only
  rw [Second.zeroWalk];rfl

theorem samples (p : 0<m) (q : a%2=0) (h : a+2*ys.count true≤m) :
    Samples m a (a+2*ys.count true) (ys.flatMap (print m)) (ys.flatMap value) := by
  induction ys generalizing a with
  | nil => simp;exact ⟨by simpa using h,by simpa using h,by simp,by simp⟩
  | cons b ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    cases b
    · simp only [List.count_cons_of_ne (by decide : false≠true)] at h ⊢
      exact (blank (by omega) p).append p (ih q h)
    rw [List.count_cons_self] at h ⊢
    rw [show a+2*(ys.count true+1)=a+2+2*ys.count true by omega]
    exact (lit (by omega) q).append p (ih (by omega) (by omega))

theorem full (p : 0<m) (h : 2*ys.count true≤m) :
    Samples m 0 m (raw m ys) (ys.flatMap value) := by
  have t := samples (a:=0) p rfl (show 0+2*ys.count true≤m by omega)
  rw [Nat.zero_add] at t
  simpa only [List.append_nil] using t.append p (skip h)

theorem blocks (ys : Word) : (ys.flatMap value).flatMap (Track.emit payload)=stream ys := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    rw [List.flatMap_cons,List.flatMap_append,ih]
    cases b <;> rfl

theorem twice (a : 0<d) : 2*quarter d=2^(2*d) := by
  rw [quarter,←Nat.pow_succ',show (2*d-1).succ=2*d by omega]

theorem cold (m : Nat) (h : 2*ys.count true≤m) : (form m ys).count false=2*m+1 := by
  have g (v : Word) : (v.flatMap token).count false=4*v.count true := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      cases b <;> simp [token,List.count_append,ih] <;> omega
  rw [form,List.count_cons_self,List.count_append,g,Choice.zeros,List.count_replicate,
    if_pos (by decide)];omega

theorem edge (a : 0<d) (h : 2*ys.count true≤quarter d) :
    (encode d ys).count false=2^(2*d)+1 := by rw [encode,cold _ h,twice a]

theorem word (a : 0<d) (bs : Word) :
    Depth.word d (d+1) bs=bs.flatMap (span (quarter d)) := by
  have e : Depth.live d (d+1)=4*quarter d := by
    rw [Depth.live,show d+(d+1)=2*d+1 by omega,Nat.pow_succ,←twice a];omega
  have g : Depth.piece d (d+1)=span (quarter d) := by
    funext b;rw [Depth.piece,Depth.coldLast,e];rfl
  rw [Depth.word,g]

theorem compiled (a : 0<d) (h : 2*ys.count true≤quarter d) :
    machine.state (true,Depth.word d 0 (encode d ys)) (3*d+3)=(false,stream ys) := by
  have f := extract (i:=2*d-1) (full (Nat.two_pow_pos _) h)
  rw [blocks] at f
  have g : machine.state (true,Depth.word d 0 (encode d ys)) (d+1+1)=
      (false,raw (quarter d) ys) := by
    rw [Weave.Machine.state,Cross.stateAt d _ (Nat.le_refl _),word a,encode,first]
  rw [show 3*d+3=d+1+1+(2*d-1+2) by omega,Weave.Machine.advance,g]
  exact f

end Rule30.TrackSpool.Edge
