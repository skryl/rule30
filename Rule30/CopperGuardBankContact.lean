import Rule30.CopperGuardBankBoard

/-!
Each address selects a genuine generated command, followed by a
second physical read with the same logical head at a common phase.
A raw-cell edit at the first read rules out any parse with its old
head, even at a different command.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (live)
open Queue.Binary (age parse State Move)
open Queue.Fast (shape)

def stamp (t x : Word) := Queue.Binary.elapsed (program t) (input x)
def time (t x : Word) (i : Nat) := period t*stamp t x i
def reads (t x : Word) (i : Nat) :=
  let c := sender t (input x)
  let s := current t x i
  let u := stamp t x i
  State c s u ∧ parse c (span t) (c.row u) i s.tape=true

variable {t x y : Word} {b : Bool} (e : t=x++b::y)
include e

theorem genuine (i : Nat) (g : b=true ∨ i≤stop t y) : reads t x i := by
  obtain ⟨a,v,l⟩ := Queue.Binary.reaches (c:=sender t (input x)) rfl (lives e i g)
  exact ⟨⟨_,a,v,l⟩,(Queue.Binary.parsed _ v l ..).mpr ⟨rfl,rfl⟩⟩

theorem advance (i : Nat) (g : b=true ∨ i+1≤stop t y) :
    let c := sender t (input x)
    let u := stamp t x i
    let s := current t x i
    reads t x i ∧ ∃ j, 0<j ∧ (∀ d,Move c (shape (program t)) (c.row u) d ↔ d=j) ∧
      u+j=stamp t x (i+1) ∧ State c (CTS.next s) (u+j) := by
  obtain ⟨a,r,h⟩ := Queue.Binary.move (loaded t (input x)) rfl (lives e (i+1) g)
  exact ⟨⟨a,r⟩,h⟩

theorem sync : stamp t x (index x)=delay t := by
  change age (index x) (current t x (index x)).tape-age 0 (input x)=_
  rw [generated e]
  change age _ (output b y)-age 0 (input x)=_
  rw [←launch e,Nat.add_sub_cancel_left]

theorem meeting :
    GuardMeet.Meeting (program t) (sender t (input x)) (input x) (index x)
      (tick t) (port t (input x)+31) := by
  refine ⟨rfl,lives e _ (Or.inr (by have := ahead e;unfold stop;omega)),
    Nat.le_of_eq (size x),?_,?_⟩
  · change period t*stamp t x (index x)=_
    rw [sync e];rfl
  have h := tap t (input x)
  rw [size] at h
  rw [h,position]

theorem event :
    let c := sender t (input x)
    parse c (span t) (c.row (delay t)) (index x) (output b y)=true ∧
    c.row (delay t) (c.tap (index x+1))=b ∧
    parse c (span t) (c.row (stamp t x (finish t))) (finish t) (packet b y)=true ∧
    time t x (index x)<time t x (finish t) := by
  have l := ahead e
  have u := (genuine e (index x) (Or.inr (by unfold stop;omega))).2
  have v := (genuine e (finish t) (Or.inr (by unfold stop;omega))).2
  rw [sync e,generated e] at u
  rw [regrown e] at v
  refine ⟨u,actual e,v,?_⟩
  exact Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (loaded t (input x)) rfl
    (lives e _ (Or.inr (by unfold stop;omega))) l) (Nat.two_pow_pos _)

omit e

def edit (t x : Word) := Copper.flip (run (seed t (input x)) (tick t)) (port t (input x)+31)

theorem erased (a : t=x++b::y) (k : Nat) (w : Word) :
    ¬parse (sender t (input x)) (span t) (fun i => edit t x (i+↑(tick t))) k (b::w)=true := by
  have h : (sender t (input x)).E+delay t=
      age (index x) (b::b::(!b)::true::inverse y) := launch a
  apply Queue.Binary.noHead h
  have z := tap t (input x)
  rw [size] at z
  rw [z]
  constructor
  · dsimp only
    rw [atTime,position,edit,Copper.flip,if_pos rfl,contact a]
    cases b <;> decide
  intro i l
  rw [atTime]
  dsimp only
  rw [edit,Copper.flip,if_neg (by have := position t (input x);omega)]

end Rule30.Copper.GuardBank
