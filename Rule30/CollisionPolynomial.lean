import Rule30.CollisionCutoffPin

/-! A signed sum of Boolean products. Each occurrence of a literal
changes a single command. The surviving bit of every partial product
is fed into the next factor. Its final sign controls a physical delay. -/
namespace Rule30.Collision.Polynomial
open Packet Weighted Cutoff
open Cutoff.Lace (phase)
set_option maxHeartbeats 2000000

structure Term where
  neg : Bool
  factors : List Bool

abbrev Poly := List Term

def score (neg active : Bool) : Int := if active then (if neg then -1 else 1) else 0
def Term.value (a : Term) := score a.neg (a.factors.all id)
def value (p : Poly) := (p.map Term.value).sum
def Term.times (a b : Term) : Term := ⟨a.neg ^^ b.neg,a.factors++b.factors⟩
def times (p q : Poly) : Poly := p.flatMap fun a => q.map (a.times ·)

theorem Term.product (a b : Term) : (a.times b).value=a.value*b.value := by
  rw [Term.value,Term.value,Term.value,Term.times,List.all_append]
  dsimp only
  cases a.factors.all id <;> cases b.factors.all id <;> cases a.neg <;> cases b.neg <;> decide

theorem add (p q : Poly) : value (p++q)=value p+value q := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp only [value,List.map_cons,List.cons_append,List.sum_cons] at *; rw [ih,Int.add_assoc]

theorem cons (a : Term) (p : Poly) : value (a::p)=a.value+value p := by
  simp [value]

theorem scale (a : Term) (q : Poly) : value (q.map (a.times ·))=a.value*value q := by
  induction q with
  | nil => simp [value]
  | cons b q ih => rw [List.map_cons,cons,cons,a.product,ih,Int.mul_add]

theorem product (p q : Poly) : value (times p q)=value p*value q := by
  induction p with
  | nil => simp [times,value]
  | cons a p ih =>
    rw [show times (a::p) q=q.map (a.times ·)++times p q by rfl,add,scale,ih,cons,Int.add_mul]

def gate (b : Bool) : List Op := [2,0,if b then 0 else 2,0,1]
def close (neg : Bool) : List Op :=
  if neg then [2,1,minus,0,minus,0,minus,0,minus,0,minus,2]
  else [2,plus,1,plus,1,plus,1,plus,1,plus,0,2]
def scan (u : List Bool) : List Op := u.flatMap gate
def group (a : Term) := scan a.factors ++ close a.neg
def program (p : Poly) := p.flatMap group
def size (p : Poly) := (p.map fun a => 5*a.factors.length+12).sum

theorem factor (a b : Bool) :
    result (phase a) (gate b)=phase (a&&b) ∧
    duration (phase a) (gate b)=1080 ∧ cells (gate b)=1630 := by decide +revert +kernel

theorem release (a n : Bool) :
    result (phase a) (close n)=1 ∧
    (duration (phase a) (close n) : Int)=2592+60*score n a ∧
    cells (close n)=3912 := by decide +revert +kernel

theorem multiply (a : Bool) (u : List Bool) :
    result (phase a) (scan u)=phase (a&&u.all id) ∧
    duration (phase a) (scan u)=1080*u.length ∧ cells (scan u)=1630*u.length := by
  induction u generalizing a with
  | nil => simp [scan,result,duration,cells]
  | cons b u ih =>
    obtain ⟨s,t,w⟩ := Lace.join (gate b) (scan u) (phase a)
    obtain ⟨r,m,n⟩ := factor a b
    obtain ⟨e,d,c⟩ := ih (a&&b)
    rw [show scan (b::u)=gate b++scan u by rfl,s,t,w,r,m,n,e,d,c,List.length_cons,List.all_cons]
    exact ⟨by simp [Bool.and_assoc],by omega,by omega⟩

theorem term (a : Term) :
    result 1 (group a)=1 ∧
    (duration 1 (group a) : Int)=216*↑(5*a.factors.length+12:Nat)+60*a.value ∧
    cells (group a)=326*(5*a.factors.length+12) := by
  obtain ⟨s,t,w⟩ := Lace.join (scan a.factors) (close a.neg) (phase true)
  obtain ⟨r,m,n⟩ := multiply true a.factors
  rw [Bool.true_and] at r
  obtain ⟨e,d,c⟩ := release (a.factors.all id) a.neg
  change result (phase true) (group a)=1 ∧ (duration (phase true) (group a):Int)=_ ∧ _
  rw [group,s,t,w,r,m,n,e,c,Term.value]
  exact ⟨rfl,by omega,by omega⟩

theorem timed (p : Poly) :
    result 1 (program p)=1 ∧
    (duration 1 (program p) : Int)=216*↑(size p)+60*value p ∧
    cells (program p)=326*size p ∧ 60*value p≤216*↑(size p) := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl,Int.le_refl _⟩
  | cons a p ih =>
    obtain ⟨s,t,w⟩ := Lace.join (group a) (program p) 1
    obtain ⟨r,m,n⟩ := term a
    have h : a.value≤1 := by unfold Term.value score;cases a.neg <;> cases a.factors.all id <;> decide
    rw [show program (a::p)=group a++program p by rfl,s,t,w,r,n,ih.1,ih.2.2.1,
      show size (a::p)=5*a.factors.length+12+size p by rfl,cons]
    exact ⟨rfl,by omega,by omega,by omega⟩

end Rule30.Collision.Polynomial
