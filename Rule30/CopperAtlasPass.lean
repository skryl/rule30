import Rule30.CopperAtlasCode

/-! The initial tape is consumed in one pass. The complete first bank is consumed and rewritten in a second pass. Only then does the generated decision become the queue head. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
variable (p : Program)

theorem slot (k : Nat) (h : k≤23) : k%span p=k :=
  Nat.mod_eq_of_lt (by have := large p;omega)

theorem load (w v : Word) :
    after (cfg p 0 (blocks (literal p) w++v)) (cost p w)=
      cfg p 0 (v++blocks (first p) w) := by
  apply many
  intro b u
  have h : b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [literal,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl

theorem copy (w v : Word) :
    after (cfg p 7 (blocks (first p) w++v)) (cost p w)=
      cfg p 7 (v++blocks (second p) w) := by
  apply many
  intro b u
  have h : 15+b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [first,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl

theorem convert (w v : Word) :
    after (cfg p 15 (blocks (second p) w++v)) (cost p w)=
      cfg p 15 (v++encode w) := by
  apply many
  intro b u
  have h : 5+b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [second,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl


def input (w : Word) (a b : Bool) := blocks (literal p) w++tag a b
def start (w : Word) (a b : Bool) := CTS.initial (program p) (input p w a b)
def current (w : Word) (a b : Bool) := state (program p) (input p w a b)
def index (w : Word) := cost p w+7
def batch (w : Word) (a b : Bool) := blocks (first p) w++framed a b
def path (w : Word) := blocks (first p) w++[false,true,true]
def send (w : Word) := index p w+(cost p w+3)
def choice (w : Word) (a b : Bool) := a::b::true::true::false::blocks (second p) w
def count (a b : Bool) := a.toNat+b.toNat
def finish (w : Word) := send p w+5+cost p w
def enter (w : Word) (a b : Bool) := finish p w+count a b
def stop (w : Word) (a b : Bool) := enter p w a b+24*w.length

variable (w : Word) (a b : Bool)

theorem length : (input p w a b).length=index p w := by
  rw [input,List.length_append,literalSize];rfl

theorem pathSize : (path p w).length=cost p w+3 := by
  rw [path,List.length_append,firstSize];rfl

theorem pathTime : index p w+(path p w).length=send p w := by rw [pathSize];rfl

theorem transition (i j : Nat) :
    current p w a b (i+j)=after (current p w a b i) j := plus _ i j

theorem store :
    current p w a b (cost p w)=cfg p 0 (tag a b++blocks (first p) w) :=
  load p w _

theorem beforeLeft :
    current p w a b (cost p w+2)=cfg p 2
      ((!a)::a::false::(!b)::b::blocks (first p) w) := by
  rw [transition,store]
  exact skip p 0 2 _

theorem beforeRight :
    current p w a b (cost p w+5)=cfg p 5
      ((!b)::b::(blocks (first p) w++left a)) := by
  rw [show cost p w+5=cost p w+2+3 by omega,transition,beforeLeft]
  change CTS.next (CTS.next (CTS.next (cfg p 2 _)))=_
  cases a <;> simp only [Bool.not_true,Bool.not_false,step,if_pos rfl,
    if_neg Bool.false_ne_true,List.cons_append,List.append_nil,
    slot p 2 (by decide),slot p 3 (by decide)] <;> rfl

theorem generated : current p w a b (index p w)=cfg p 7 (batch p w a b) := by
  rw [show index p w=cost p w+5+2 by unfold index;omega,transition,beforeRight]
  change CTS.next (CTS.next (cfg p 5 _))=_
  cases b <;> simp only [Bool.not_true,Bool.not_false,step,if_pos rfl,
    if_neg Bool.false_ne_true,List.cons_append,List.append_nil,List.append_assoc,
    slot p 5 (by decide),slot p 6 (by decide)] <;> rfl

theorem packed : current p w a b (index p w+cost p w)=
    cfg p 7 (framed a b++blocks (second p) w) := by
  rw [transition,generated]
  exact copy p w _

theorem decision : current p w a b (send p w)=cfg p 10 (choice p w a b) := by
  rw [send,←Nat.add_assoc,transition,packed]
  change CTS.next (CTS.next (CTS.next (cfg p 7
    (false::true::true::choice p w a b))))=_
  rw [step,if_neg Bool.false_ne_true,List.append_nil,
    step,if_pos rfl,slot _ _ (by decide),show rule p 8=[] from rfl,List.append_nil,
    step,if_pos rfl,slot _ _ (by decide),show rule p 9=[] from rfl,List.append_nil]

end Rule30.Copper.Atlas
