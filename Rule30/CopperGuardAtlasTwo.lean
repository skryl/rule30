import Rule30.CopperGuardAtlasLens

/-!
Two actual Track passes expand the sheet. Their total command
count depends only on the sheet length and population. No
phase is reset. The following pass starts from the expanded
lookup word, with the same eight-rule table.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

def seed : Word → Word
  | [] => [false]
  | a::v => false::false::a::false::seed v

def page : Word → Word
  | [] => [false]
  | a::v => false::a::page v

variable (v : Word)

theorem dimensions : (seed v).length=4*v.length+1 ∧
    (page v).length=2*v.length+1 ∧ (page v).count true=v.count true := by
  induction v with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a v ih =>
    rw [seed,page]
    simp only [List.length_cons,List.count_cons,ih.1,ih.2.1,ih.2.2]
    simp
    omega

theorem reduced : Track.thin (seed v)=page v ∧ Track.thin (page v).tail=v := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons a v ih =>
    rw [seed,page,Track.thin,Track.thin,ih.1,List.tail_cons]
    constructor
    · rfl
    cases v <;> exact congrArg (a::·) ih.2

theorem costTrue : cost (table P) (true,v)=20*v.length+32*v.count true := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [GuardTrack.generation,ih,(GuardTrack.packetLength P a).2]
    cases a <;> simp [List.count_cons,Track.emit,P] <;> omega

theorem produced : (machine P).state (false,seed v) 2=(false,image v) := by
  obtain ⟨a,b,_⟩ := dimensions v
  rw [Machine.state,Machine.state,Machine.state,Track.halve,a,
    show (4*v.length+1)%2=1 by omega,show decide (1=1)=true from rfl,
    (reduced v).1,Track.substitute,b,
    show decide ((2*v.length+1)%2=0)=false from decide_eq_false (by omega),
    (reduced v).2]
  rfl

theorem costTwo : GuardTrack.schedule P (seed v) 2=
    120*v.length+40+32*v.count true := by
  obtain ⟨a,b,g⟩ := dimensions v
  rw [GuardTrack.schedule,Weave.clock,Weave.clock,Weave.clock,table,
    Machine.simulated,Machine.simulated,Machine.state,Machine.state,Machine.state,
    Track.halve,a,show (4*v.length+1)%2=1 by omega,show decide (1=1)=true from rfl,
    (reduced v).1,←table,GuardTrack.thinning,costTrue,b,g,a]
  omega

def loadAt (h n : Nat) := 120*samples h n+40+32*(3*n+1)
def tape (h : Nat) (f : Nat → Bool) (z : Word) := seed (sheet h f z)
def word (h : Nat) (f : Nat → Bool) (z : Word) := image (sheet h f z)

variable (h : Nat) (f : Nat → Bool) (z : Word)

theorem transfer (r : room h z.length) :
    atCommand P (tape h f z) (loadAt h z.length)=start (table P) (false,word h f z) := by
  have u := GuardTrack.runTo P (tape h f z) 2
  have a := balanced h f z r
  rw [tape,costTwo,a.1,a.2,produced] at u
  exact u

theorem later (r : room h z.length) (i : Nat) :
    atCommand P (tape h f z) (loadAt h z.length+i)=atCommand P (word h f z) i := by
  have q := transfer h f z r
  rw [atCommand,Queue.Flare.Focus.Path.state] at q
  rw [atCommand,Queue.Flare.Focus.Path.state,Code.plus,q,atCommand,
    Queue.Flare.Focus.Path.state,GuardTrack.initial]

end Rule30.Copper.GuardAtlas
