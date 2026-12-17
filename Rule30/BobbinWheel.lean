import Rule30.BobbinTallyResult

/-! Every phase-four coded page contains three populations. The
fourth cells are one of them. They feed precisely the third future
population, including after arbitrary simultaneous source edits. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def flag (d : Mark) := decide (d=2)
def first (d : Mark) : Mark := [1,2,3,3][d.val]!
def insert (d : Mark) (z : Bool) : Page := first d::(if z then [0] else [])
def digits (v : Page) := v.map flag
def mass (v : Page) := total (digits v)
def ahead (v : Page) := total (v.map (fun d => decide (d=1)))
def further (v : Page) := total (v.map (fun d => decide (d=0)))
def shift (v : Page) := v.flatMap (fun d => insert d (flag d))
def rotate (v : Page) : Nat → Page
  | 0 => v
  | n+1 => shift (rotate v n)

def update : Page → Word → Page
  | d::v,z::w => insert d z++update v w
  | _,_ => []

theorem letter (d : Mark) (b : Bool) :
    Maps ((atom d).set 3 b) (enc (insert d b)) ∧
    mass (insert d b)=(decide (d=1)).toNat ∧
    ahead (insert d b)=(decide (d=0)).toNat ∧
    further (insert d b)=b.toNat ∧ (insert d b).length=1+b.toNat := by
  unfold Maps
  decide +revert

theorem full (d : Mark) :
    (atom d)[3]?=some (flag d) ∧ (atom d).set 3 (flag d)=atom d ∧
    Alphabet.active d=(flag d).toNat+(decide (d=1)).toNat+(decide (d=0)).toNat := by
  decide +revert

theorem count (v : Page) : Alphabet.count v=mass v+ahead v+further v := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [Alphabet.count,ih,(full d).2.2]
    simp only [mass,ahead,further,digits,List.map_cons,total]
    omega

theorem intact (v : Page) : update v (digits v)=shift v := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [digits,List.map_cons,update,←digits,ih,shift,shift,List.flatMap_cons]

theorem step (v : Page) : Maps (enc v) (enc (shift v)) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons d v ih =>
    have x := (letter d (flag d)).1
    rw [(full d).2.1] at x
    rw [Alphabet.cons,shift,List.flatMap_cons,enc,enc,List.flatMap_append]
    exact Weft.joined x ih

variable {v : Page} {a : Word}

theorem transfer (g : a.length=v.length) :
    mass (update v a)=ahead v ∧ ahead (update v a)=further v ∧
    further (update v a)=total a ∧ (update v a).length=v.length+total a := by
  induction v generalizing a with
  | nil => cases a <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | contradiction
  | cons d v ih =>
    cases a with
    | nil => contradiction
    | cons z a =>
      obtain ⟨m,q,u,l⟩ := ih (Nat.succ.inj g)
      obtain ⟨_,f,s,t,n⟩ := letter d z
      rw [update,List.length_append,n,l,List.length_cons,total]
      simp only [mass,digits,ahead,further,List.map_cons,List.map_append,Tally.combine,total] at m q u f s t ⊢
      exact ⟨by rw [f,m],by rw [s,q],by rw [t,u],by omega⟩

theorem regular (v : Page) :
    mass (shift v)=ahead v ∧ ahead (shift v)=further v ∧
    further (shift v)=mass v ∧ (shift v).length=v.length+mass v := by
  rw [←intact]
  exact transfer (show (digits v).length=v.length from List.length_map _)

theorem fixed (v : Page) : Alphabet.count (shift v)=Alphabet.count v := by
  obtain ⟨a,b,c,_⟩ := regular v
  rw [count,count,a,b,c]
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
