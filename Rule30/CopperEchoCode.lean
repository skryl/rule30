import Rule30.CopperAtlasResult

/-! An autonomous cyclic tag stream with a guard regenerated on every complete tape generation. The low marker's second high is the only writer of a fresh 0110. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
/-- A true data bit emits its corresponding program rule on residue 17.
The other two writing residues serve only the renewable packets. -/
def symbol (b : Bool) := zeros 17++b::zeros 6
def encode := blocks symbol
def head (first a : Bool) : Word :=
  [false,!first,!a,a,!first,!first && a]
def guard (p : Program) (first a : Bool) := head first a++zeros (span p-6)
def label (p : Program) (a : Bool) := guard p false a

def rule (p : Program) (i : Nat) : Word :=
  if i%24=2 then label p false else
  if i%24=3 then label p true else
  if i%24=17 then encode (p.rules ⟨i/24%p.size,Nat.mod_lt _ p.positive⟩) else []

def program (p : Program) : Program :=
  ⟨span p,by have := large p;omega,fun i => rule p i.val⟩

def cfg (p : Program) (k : Nat) (w : Word) : Config (program p) :=
  ⟨⟨k%span p,Nat.mod_lt _ (program p).positive⟩,w⟩

theorem step (p : Program) (k : Nat) (b : Bool) (v : Word) :
    CTS.next (cfg p k (b::v))=cfg p (k+1) (v++if b then rule p (k%span p) else []) := by
  cases b <;> simp [cfg,CTS.next,program]

theorem cyclic (p : Program) (k m : Nat) (w : Word) :
    cfg p (k+m*span p) w=cfg p k w := by
  simp [cfg]

theorem skip (p : Program) (k m : Nat) (v : Word) :
    after (cfg p k (zeros m++v)) m=cfg p (k+m) v := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ,List.cons_append,Nat.add_comm m 1,add]
    change after (CTS.next (cfg p k (false::(zeros m++v)))) m=_
    rw [step,if_neg Bool.false_ne_true,List.append_nil,ih,←Nat.add_assoc]

theorem guardSize (p : Program) (first a : Bool) :
    (guard p first a).length=span p := by
  rw [guard,List.length_append,show (head first a).length=6 from rfl,zeros,
    List.length_replicate];have := large p;omega

theorem appended (v w : Word) : encode (v++w)=encode v++encode w := by
  unfold encode
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.cons_append,blocks,blocks,ih,List.append_assoc]

theorem size (w : Word) : (encode w).length=24*w.length := by
  unfold encode
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.length_append,ih,List.length_cons,show (symbol b).length=24 from rfl]
    omega

theorem wrap (p : Program) (k h : Nat) (u : h<24) :
    (24*k+h)%span p=24*(k%p.size)+h := by
  rw [Nat.add_comm,Atlas.wrap p _ _ u,Nat.add_comm]

theorem slot (p : Program) (k h : Nat) (v : h<17) :
    rule p ((24*k+h)%span p)=
      if h=2 then label p false else if h=3 then label p true else [] := by
  rw [wrap p _ _ (by omega),rule,show (24*(k%p.size)+h)%24=h by omega,if_neg (show h≠17 by omega)]

theorem payloadRule (p : Program) (k : Fin p.size) :
    rule p ((24*k.val+17)%span p)=encode (p.rules k) := by
  rw [wrap p _ _ (by decide),Nat.mod_eq_of_lt k.isLt,rule,
    show (24*k.val+17)%24=17 by omega,if_neg (by decide),if_neg (by decide),if_pos rfl]
  apply congrArg encode
  apply congrArg p.rules
  apply Fin.ext
  simp only [show (24*k.val+17)/24=k.val by omega,Nat.mod_eq_of_lt k.isLt]

end Rule30.Copper.Echo
