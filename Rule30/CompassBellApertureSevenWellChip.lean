import Rule30.CompassBellApertureSevenSpringEffect

/-!
A larger clock alphabet for the two-slot moving frame. WellChip,
WellRows, WellData and WellRounds specialize the prefix scanner of
SevenChip, SevenRows, SevenData and SevenRounds. The new final
pass reinstalls glyphs and can expose a marked active head while
retaining the ability to continue through that head.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag
open Scan (Digit Line final bit tag binary)

-- The two-slot program advances one pulse at a time.
abbrev Time := Fin 560

inductive Token
  | kc (x : Digit)
  | sc
  | dc (t : Time) (x y : Digit)
  | ec (t : Time)
  | kd (x : Digit)
  | sd (b : Bool)
  | dd (t : Time) (x y : Digit)
  | ed (t : Time)
  | ki (x : Digit)
  | si
  | di (t : Time) (x y : Digit)
  | ei (t : Time) (p : Phase)
  | beginTap
  | ticket (b : Bool)
  | endTap
  deriving DecidableEq, Repr

open Token

private def enum {m : Nat} (f : Fin m → List Token) := (List.ofFn f).flatten
private theorem mem_enum {m : Nat} (f : Fin m → List Token) (i : Fin m)
    {a : Token} (h : a ∈ f i) : a ∈ enum f :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

def alphabet : List Token :=
  [ticket false,ticket true,beginTap,endTap,sc,sd false,sd true,si] ++ enum (fun x => [kc x,kd x,ki x]) ++
  enum (fun t => [ec t,ed t] ++ enum (fun p => [ei t p]) ++
    enum (fun x => enum (fun y => [dc t x y,dd t x y,di t x y])))

private theorem all (a : Token) : a ∈ alphabet := by
  cases a with
  | sc | si | beginTap | endTap => simp [alphabet]
  | sd b | ticket b => cases b <;> simp [alphabet]
  | kc x | kd x | ki x =>
    exact List.mem_append_left _ (List.mem_append_right _ (mem_enum _ x (by simp)))
  | ec t | ed t =>
    exact List.mem_append_right _ (mem_enum _ t (by simp))
  | ei t p =>
    exact List.mem_append_right _ (mem_enum _ t (List.mem_append_left _
      (List.mem_append_right _ (mem_enum _ p (by simp)))))
  | dc t x y | dd t x y | di t x y =>
    exact List.mem_append_right _ (mem_enum _ t (List.mem_append_right _
      (mem_enum _ x (mem_enum _ y (by simp)))))

def offset : Token → Phase
  | kc z => Scan.phase z
  | sd b => if b then 5 else 0
  | dd _ _ z => Scan.phase z
  | ei _ p => 0-p
  | beginTap => 7
  | endTap => 1
  | _ => 0

def pack (g : Twist.Command) (x : Nat) := train 3 (Motion.prepend 30 (Twist.glyph g) x)
def datum (t : Time) (x : Digit) := di t x x
def marked (b : Bool) := [beginTap,ticket b,endTap]
def start (t : Time) (b : Bool) := datum t (binary b true)
def literals (t : Time) (g : Twist.Command) :=
  (List.range 75).map (fun i => datum t (binary ((pack g 0).testBit i) (decide (i=73))))

def reload (t : Time) := decide (t.val=279 ∨ t.val=559)
def command (g : Twist.Command) (t : Time) := if t.val=279 then g else Ripple.keep
def probe (t : Time) := decide (t.val=27)

def cell (g : Twist.Command) (t : Time) (a b c : Digit) : List Token :=
  let v := localRule (bit a) (bit b) (bit c)
  if tag b then
    if tag c then
      if reload t then
        [start (t+1) false,start (t+1) false] ++ literals (t+1) (command g t)
      else [start (t+1) false]
    else if tag a then
      if reload t then [] else [start (t+1) (Seven.clock (t.val+1))]
    else if probe t then marked v
    else [datum (t+1) (binary v (!reload t))]
  else [datum (t+1) (binary v false)]

/-- The data and end-token updates used in a final pass.
All earlier passes, binary encoding and ticket handling are shared. -/
structure Profile where
  emitCell : Twist.Command → Time → Digit → Digit → Digit → List Token
  advance : Time → Time

def moving : Profile := ⟨cell,(·+1)⟩

structure Engine (P : Profile) where
  gate : Twist.Command
  symbols : List Token
  complete : ∀ a, a∈symbols

abbrev Scheme := Engine moving

def engine (P : Profile) (g : Twist.Command) : Engine P := ⟨g,alphabet,all⟩

def setup (g : Twist.Command) : Scheme := ⟨g,alphabet,all⟩

variable {P : Profile} (σ : Engine P)

def blanks (u : Time) := [datum u 0,datum u 0]
def padding (t : Time) := blanks (t+1)

def finish (t : Time) (x y z : Digit) := P.emitCell σ.gate t (x-2*z+y) (x-z) x

def emit (p : Phase) : Token → List Token
  | kc x => [kd (Scan.half p+x)]
  | sc => [sd (decide (p=4))]
  | dc t x y => [dd t x y]
  | ec t => [ed t]
  | kd x => if p=4 then [ki 2,ki 0] else [ki x]
  | sd _ => [si]
  | dd t x y =>
    let z := Scan.half p+y
    if final p then finish σ t x y z else [di t x z]
  | ed t =>
    if final p then blanks (P.advance t) ++ [ei (P.advance t) p] else [ei t p]
  | ki x => [kc x]
  | si => [sc]
  | di t x y => [dc t x y]
  | ei t _ => [ec t]
  | beginTap | endTap => []
  | ticket b => [dc 28 (binary b true) (binary b true)]

private theorem enumLength {m : Nat} (f : Fin m → List Token) (n : Nat)
    (h : ∀ i,(f i).length=n) : (enum f).length=m*n := by
  have flat (l : List (List Token)) (p : ∀ a∈l,a.length=n) : l.flatten.length=l.length*n := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatten_cons,List.length_append,p a (by simp),ih (fun b z => p _ (by simp [z])),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [enum,flat,List.length_ofFn]
  intro a e
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
  exact h i

theorem alphabetLength : alphabet.length=32500 := by
  rw [alphabet,List.length_append,List.length_append,enumLength _ 3 (fun _ => rfl)]
  rw [enumLength _ 58]
  · rfl
  intro t
  rw [List.length_append,List.length_append,enumLength _ 1 (fun _ => rfl),enumLength _ 12]
  · rfl
  intro x
  rw [enumLength _ 3 (fun _ => rfl)]

def scanner : Table Token := ⟨σ.symbols,σ.complete,ticket true,offset,emit σ⟩

theorem sizeOfProgram (g : Twist.Command) : (scanner (setup g)).program.size=260000 := by
  change alphabet.length*8=260000
  rw [alphabetLength]

theorem item (q : Phase) (a : Token) (e : a≠ticket true) :
    (scanner σ).Pass q [a] (q+offset a) (emit σ q a) := (scanner σ).single q a e

end Rule30.Watched.Control.Seven.Edge.Well
