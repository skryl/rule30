import Rule30.CopperWeftBoard
import Rule30.BobbinLaceWrite

/-! The alternating program saves a bit in the register and checks it on the next instruction. Each input bit has a separate set of initial sites. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo.Lace (Pairs)

def store (a : Bool) : Command
  | .first => if a then .third else .first
  | _ => .second

def check (b : Bool) : Command
  | .first => if b then .second else .first
  | .second => .second
  | .third => if b then .first else .second

def drive (t a : Bool) : Command := if t then check a else store a

def script : Bool → List Bool → Script
  | _,[] => []
  | t,a::u => drive t a::script (!t) u

def line (u : List Bool) := board (script false u) .first

def digits (u : Pairs) := u.flatMap fun p => [p.1,p.2]

theorem scriptSize (t : Bool) (u : List Bool) : (script t u).length=u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih => rw [script,List.length_cons,List.length_cons,ih]

theorem wiring (t : Bool) (u : List Bool) (k : Nat) :
    (script t u)[k]?=u[k]?.map (drive (t ^^ decide (k%2=1))) := by
  induction u generalizing t k with
  | nil => simp [script]
  | cons a u ih =>
    rw [script]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih]
      congr 2
      by_cases b : k%2=1
      · simp [b,show (k+1)%2≠1 by omega]
      simp [b,show (k+1)%2=1 by omega]

theorem literal (i : Int) (u v : List Bool) (l : u.length=v.length)
    (h : u[owner u.length i]?=v[owner u.length i]?) : line u i=line v i := by
  apply isolated
  · rw [scriptSize,scriptSize,l]
  rw [wiring,wiring,scriptSize,h]

def encoding := code (fun u => padded 0 (script false u)) (fun _ => .first)

theorem install (u : List Bool) : encoding.row u=line u :=
  encoded _ _ _

theorem digitsSize (u : Pairs) : (digits u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [digits,List.flatMap_cons,List.length_append,List.length_cons]
    change 2+(digits u).length=_
    rw [ih,List.length_cons];omega

def commands (u : Pairs) := script false (digits u)

theorem pair (a b : Bool) (u : Pairs) :
    commands ((a,b)::u)=store a::check b::commands u := rfl

theorem append (u v : Pairs) : commands (u++v)=commands u++commands v := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [List.cons_append,pair,pair,ih,List.cons_append,List.cons_append]

end Rule30.Copper.Weft
