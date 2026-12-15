import Rule30.ForwardLoomRatioCut
import Rule30.WatchHeadCanalStemDelay

/-! A fixed four-phase table. Each selected symbol of the prefix
writes a full lap of zeroes. The final data bit can write a word
whose second-generation child launches the first marked command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open Flare.Focus.Path (state)

def blank : Word := [false,false,false,false]
def child : Word := [false,true,false,true,false]

def program : CTS.Program := ⟨4,by decide,fun i => match i.val with
  | 0 => blank
  | 1 => [true]
  | 2 => child
  | _ => []⟩

def goal : Plan.Target := ⟨program,⟨3,by change 3<4;decide⟩,6,by decide,by
  intro i
  change (match i.val with
    | 0 => blank
    | 1 => [true]
    | 2 => child
    | _ => ([] : Word)).length ≤ 6
  split <;> decide⟩

def raw : Word → Bool → Word
  | [], c => [false,false,c]
  | x::xs, c => x::false::false::false::raw xs c

def weight : Word → Nat
  | [] => 0
  | x::xs => x.toNat+weight xs

def pads : Nat → Word
  | 0 => []
  | m+1 => blank++pads m

def initial := CTS.initial program
def start (xs : Word) (c : Bool) := initial (raw xs c)
def onThree (w : Word) : CTS.Config program := ⟨⟨3,by change 3<4;decide⟩,w⟩
def index (xs : Word) := 4*(xs.length+weight xs)+15
def payload : Word := [true,false,true]
def marked (xs : Word) (c : Bool) := Halts CTS.next goal.marked (start xs c)

structure Batch (x : CTS.Config program) (r : Nat) (y : CTS.Config program) : Prop where
  endAt : iterateSource CTS.next x r=y
  legal : ∀ i<r, ¬CTS.halted (iterateSource CTS.next x i) ∧
    ¬goal.marked (iterateSource CTS.next x i)

theorem Batch.chain {x y z : CTS.Config program} {r s : Nat}
    (h : Batch x r y) (q : Batch y s z) : Batch x (r+s) z := by
  constructor
  · rw [Latch.Scan.add,h.endAt,q.endAt]
  intro i l
  by_cases a : i<r
  · exact h.legal i a
  rw [show i=r+(i-r) by omega,Latch.Scan.add,h.endAt]
  exact q.legal _ (by omega)

def valid (s : CTS.Config program) :=
  s.tape.head?.isSome && !(s.phase.val == 3 && s.tape.head? == some true)

theorem decode {s : CTS.Config program} (h : valid s=true) :
    ¬CTS.halted s ∧ ¬goal.marked s := by
  constructor
  · intro p
    rw [valid,show s.tape=[] from p] at h
    contradiction
  rintro ⟨p,q⟩
  have u : s.phase.val=3 := congrArg Fin.val p
  rw [valid,u,q] at h
  contradiction

theorem block (x : Bool) (w : Word) :
    Batch (initial (x::false::false::false::w)) 4
      (initial (w++if x then blank else [])) := by
  constructor
  · cases x <;> simp [iterateSource,CTS.next,program,initial,CTS.initial,List.append_assoc] <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with k|k|k|k <;> rw [k] <;>
    cases x <;> apply decode <;> simp [valid,iterateSource,CTS.next,program,initial,CTS.initial,
      List.append_assoc] <;> decide

theorem rear (n : Nat) : pads n++blank=pads (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pads,List.append_assoc,ih]
    rfl

theorem collect (xs : Word) (c : Bool) (n : Nat) :
    Batch (initial (raw xs c++pads n)) (4*xs.length)
      (initial ([false,false,c]++pads (n+weight xs))) := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,by intro i h;contradiction⟩
  | cons x xs h =>
    have g := block x (raw xs c++pads n)
    rw [List.append_assoc] at g
    rw [List.length_cons,show 4*(xs.length+1)=4+4*xs.length by omega,weight]
    cases x
    · simp only [Bool.false_eq_true,if_false,List.append_nil] at g
      rw [show n+(false.toNat+weight xs)=n+weight xs by simp]
      exact g.chain (h n)
    simp only [if_true,rear] at g
    rw [show n+(true.toNat+weight xs)=n+1+weight xs by simp [Nat.add_assoc]]
    exact g.chain (h (n+1))

theorem last (c : Bool) (w : Word) :
    Batch (initial (false::false::c::w)) 3 (onThree (w++if c then child else [])) := by
  constructor
  · cases c <;> simp [iterateSource,CTS.next,program,initial,CTS.initial,onThree] <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with k|k|k <;> rw [k] <;>
    cases c <;> apply decode <;> simp [valid,iterateSource,CTS.next,program,initial,CTS.initial] <;> decide

theorem drain (n : Nat) (w : Word) :
    Batch (onThree (pads n++w)) (4*n) (onThree w) := by
  induction n with
  | zero => exact ⟨rfl,by intro i h;contradiction⟩
  | succ n ih =>
    rw [show 4*(n+1)=4+4*n by omega]
    refine Batch.chain (y:=onThree (pads n++w)) ⟨?_,?_⟩ ih
    · simp [iterateSource,CTS.next,program,onThree,pads,blank] <;> rfl
    intro i l
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with k|k|k|k <;> rw [k] <;>
      apply decode <;> simp [valid,iterateSource,CTS.next,program,onThree,pads,blank] <;> decide

theorem prelude (xs : Word) (c : Bool) :
    Batch (start xs c) (4*(xs.length+weight xs)+3) (onThree (if c then child else [])) := by
  have h := collect xs c 0
  simp only [pads,List.append_nil,Nat.zero_add] at h
  rw [show 4*(xs.length+weight xs)+3=4*xs.length+3+4*weight xs by omega]
  exact (h.chain (last c (pads (weight xs)))).chain (drain _ _)

theorem family : Batch (onThree child) 12 (onThree payload) := by
  constructor
  · rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
    i=10 ∨ i=11 by omega) with k|k|k|k|k|k|k|k|k|k|k|k <;> rw [k] <;> exact decode rfl

theorem path (xs : Word) : Batch (start xs true) (index xs) (onThree payload) :=
  (prelude xs true).chain family

theorem first (xs : Word) :
    goal.marked (state program (raw xs true) (index xs)) ∧
    ∀ i<index xs, ¬goal.marked (state program (raw xs true) i) := by
  refine ⟨?_,fun i h => ((path xs).legal i h).2⟩
  change goal.marked (iterateSource CTS.next (start xs true) (index xs))
  rw [(path xs).endAt]
  exact ⟨rfl,rfl⟩

theorem active (xs : Word) : Flare.Focus.Path.live program (raw xs true) (index xs) :=
  fun i h => ((path xs).legal i h).1

theorem decision (xs : Word) (c : Bool) : marked xs c ↔ c=true := by
  cases c
  · simp only [Bool.false_eq_true,iff_false]
    rintro ⟨i,hp⟩
    have z := prelude xs false
    by_cases l : i<4*(xs.length+weight xs)+3
    · exact (z.legal i l).2 hp
    rw [show i=4*(xs.length+weight xs)+3+(i-(4*(xs.length+weight xs)+3)) by omega,
      Latch.Scan.add,z.endAt] at hp
    exact Queue.silent (p:=goal) (show CTS.halted (onThree []) from rfl) _ hp
  exact ⟨fun _ => rfl,fun _ => ⟨_,(first xs).1⟩⟩

theorem length (xs : Word) (c : Bool) : (raw xs c).length=4*xs.length+3 := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [raw,h];omega

theorem bound (xs : Word) : weight xs≤xs.length := by
  induction xs with
  | nil => simp [weight]
  | cons x xs h => cases x <;> simp [weight] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
