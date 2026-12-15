import Rule30.CompassBellApertureSevenPass
import Rule30.CompassBellApertureSevenClock

/-!
One fixed token alphabet and cyclic table. A round scans the clock,
then the data, then copies the result and resets the phase. The same
table handles every tape width and every number of rounds.
-/
namespace Rule30.Watched.Control.Seven.Scan
open Tag

abbrev Time := Fin 7

def phase (z : Digit) : Phase := ⟨2*z.val,by omega⟩
def half (p : Phase) : Digit := ⟨p.val/2,by omega⟩
def carry (last : Bool) (z : Digit) : Phase := phase z+(if last then 1 else 0)
def final (p : Phase) := decide (p.val%2=1)

theorem plus (u v : Digit) : phase u+phase v=phase (u+v) :=
  (show ∀ a b : Digit,phase a+phase b=phase (a+b) by decide) u v

theorem advance (b : Bool) (u v : Digit) :
    carry b u+phase v=carry b (u+v) :=
  (show ∀ c : Bool,∀ a b : Digit,carry c a+phase b=carry c (a+b) by decide +kernel) b u v

theorem recover (b : Bool) (v : Digit) : half (carry b v)=v ∧ final (carry b v)=b :=
  (show ∀ c : Bool,∀ u : Digit,half (carry c u)=u ∧ final (carry c u)=c by decide) b v

def binary (a b : Bool) : Digit := ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩
def bit (u : Digit) := decide (u.val%2=1)
def tag (u : Digit) := decide (2≤u.val)

theorem read (a b : Bool) : bit (binary a b)=a ∧ tag (binary a b)=b := by
  cases a <;> cases b <;> decide

def gate (t : Time) (a b c : Digit) :=
  decide (t=0) && tag b && tag c && !bit a && (bit b || bit c)

def cell (t : Time) (a b c : Digit) (boundary : Bool := decide (t≠0)) :=
  let first := tag b && !(tag a || tag c)
  let left := if first then boundary else bit a
  binary (localRule left (bit b) (bit c)) (tag b)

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
  | flag
  deriving DecidableEq, Repr

open Token

private def enum {m : Nat} (f : Fin m → List Token) := (List.ofFn f).flatten
private theorem mem_enum {m : Nat} (f : Fin m → List Token) (i : Fin m)
    {a : Token} (h : a ∈ f i) : a ∈ enum f :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

def alphabet : List Token :=
  [sc,sd false,sd true,si,flag] ++ enum (fun x => [kc x,kd x,ki x]) ++
  enum (fun t => [ec t,ed t] ++ enum (fun p => [ei t p]) ++
    enum (fun x => enum (fun y => [dc t x y,dd t x y,di t x y])))

private theorem all (a : Token) : a ∈ alphabet := by
  cases a with
  | sc | si | flag => simp [alphabet]
  | sd b => cases b <;> simp [alphabet]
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
  | kc z => phase z
  | sd b => if b then 5 else 0
  | dd _ _ z => phase z
  | ei _ p => 0-p
  | flag => 1
  | _ => 0

def alert := List.replicate 8 flag


/-- The terminal pass can use another local test and replenish a
periodic tail. Both choices are fixed in the finite program table. -/
structure Scheme where
  test : Time → Digit → Digit → Digit → Bool
  extra : Nat
  fill : Time → Nat → Digit
  boundary : Time → Bool

def plain : Scheme := ⟨gate,2,(fun _ _ => 0),fun t => decide (t≠0)⟩

variable (σ : Scheme)

def padding (t : Time) :=
  (List.range σ.extra).flatMap
    (fun i => [di (t+1) (σ.fill t i) (σ.fill t i)])

def finish (t : Time) (x y z : Digit) : List Token :=
  let a := x-2*z+y
  let b := x-z
  let v := cell t a b x (σ.boundary t)
  (if σ.test t a b x then alert else []) ++ [di (t+1) v v]

def emit (p : Phase) : Token → List Token
  | kc x => [kd (half p+x)]
  | sc => [sd (decide (p=4))]
  | dc t x y => [dd t x y]
  | ec t => [ed t]
  | kd x => if p=4 then [ki 2,ki 0] else [ki x]
  | sd _ => [si]
  | dd t x y =>
    let z := half p+y
    if final p then finish σ t x y z else [di t x z]
  | ed t =>
    if final p then padding σ t ++ [ei (t+1) p] else [ei t p]
  | ki x => [kc x]
  | si => [sc]
  | di t x y => [dc t x y]
  | ei t _ => [ec t]
  | flag => []

def scanner : Table Token := ⟨alphabet,all,flag,offset,emit σ⟩



theorem item (q : Phase) (a : Token) (e : a≠flag) :
    (scanner σ).Pass q [a] (q+offset a) (emit σ q a) := (scanner σ).single q a e

theorem alarm_now (as : List Token) : (scanner σ).reach 0 (flag::as) :=
  ((scanner σ).empty 0).expose as

theorem proceed (p : Phase) (a : Token) (as : List Token)
    (h : (scanner σ).reach (p+offset a) (as++emit σ p a)) : (scanner σ).reach p (a::as) := by
  by_cases v : p=0 ∧ a=flag
  · rcases v with ⟨rfl,rfl⟩;exact alarm_now σ _
  obtain ⟨_,_,e⟩ := (scanner σ).step _ _ v as
  exact e.push h

private theorem fire (p : Phase) (n : Nat) (h : p=0 ∨ 8<n+p.val) (e : n>0)
    (xs : List Token) : (scanner σ).reach p (List.replicate n flag++xs) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    by_cases a : p=0
    · subst p;exact alarm_now σ _
    have hr : 8<n+1+p.val := h.resolve_left a
    have l : p.val>0 := Nat.pos_of_ne_zero (fun u => a (Fin.ext u))
    apply proceed σ
    rw [emit,List.append_nil,offset]
    by_cases b : p.val=7
    · rw [show p+1=0 by apply Fin.ext;rw [Fin.val_add,b];rfl]
      have : n>0 := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      rw [List.replicate_succ,List.cons_append]
      exact alarm_now σ _
    apply ih
    · right;rw [Fin.val_add,show (1:Phase).val=1 by rfl];omega
    omega

theorem fired (q : Phase) (xs ys : List Token) :
    (scanner σ).reach q (xs++alert++ys) := by
  induction xs generalizing q ys with
  | nil =>
    by_cases e : q=0
    · exact fire σ q 8 (.inl e) (by decide) ys
    have z : q.val>0 := Nat.pos_of_ne_zero (fun g => e (Fin.ext g))
    exact fire σ q 8 (.inr (by omega)) (by decide) ys
  | cons a xs ih =>
    rw [List.cons_append,List.cons_append]
    apply proceed σ
    rw [List.append_assoc]
    exact ih _ _

abbrev chip := scanner plain

theorem chip_size : chip.program.size=3384 := by decide +kernel

end Rule30.Watched.Control.Seven.Scan
