import Rule30.CouplerGatePack

/-! Every nonempty Track sweep ends in a Y followed by one
spacer, including a full rewrite of the program word. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def piece (v : Word) := middle (v.map some++[none])
def second (P : Word) (s : Weave.State) := middle (Weave.stream (table P) s)
def chunk (P : Word) (s : Weave.State) := Weave.input s.2++second P s
def expand (P : Word) (p b : Bool) := if p then Track.emit P b else [b]

theorem route (P : Word) (p b : Bool) :
    (table P).write p b=(expand P p b).map some++[none] := by
  cases p <;> simp [table,expand,machine,Weave.Machine.compile,Weave.Machine.route]

theorem more (b : Bool) (v : Word) : piece (b::v)=Y b++piece v := by
  rw [piece,List.map_cons,List.cons_append,middle,List.flatMap_cons];rfl

theorem formed {v : Word} (e : v≠[]) : Tagged (piece v) := by
  induction v with
  | nil => contradiction
  | cons b v ih =>
    cases v with
    | nil =>
      rw [more]
      change Tagged (Y b++(Z++[]))
      rw [List.append_nil]
      exact tagged b
    | cons d v =>
      rw [more]
      exact consY (ih (by simp)) b

theorem combine {v u : Word} (g : Tagged u) : Tagged (piece v++u) := by
  induction v with
  | nil =>
    change Tagged (Z++[]++u)
    rw [List.append_nil]
    apply prefixTag g rfl
    intro i h l
    have t : Z.length=4 := rfl
    rw [show i=0 by omega]
    simp [pair,Z,record]
  | cons b v ih =>
    rw [more,List.append_assoc]
    exact consY ih b

theorem split (P : Word) (p b : Bool) (v : Word) :
    second P (p,b::v)=piece (expand P p b)++second P (p,v) := by
  change middle ((b::v).flatMap ((table P).write p))=_
  rw [List.flatMap_cons,route,middle,List.flatMap_append];rfl

theorem taggedSecond {P : Word} {s : Weave.State} (g : P≠[]) (e : s.2≠[]) :
    Tagged (second P s) := by
  obtain ⟨p,v⟩ := s
  change v≠[] at e
  induction v with
  | nil => contradiction
  | cons b v ih =>
    rw [split]
    by_cases t : v=[]
    · rw [t,show second P (p,[])=[] from rfl,List.append_nil]
      exact formed (by cases p <;> cases b <;> simp [expand,Track.emit,g])
    exact combine (ih t)

theorem noY (v : Word) (i : Nat) (h : i%4=0) (l : i<(Weave.input v).length) :
    ¬pair (Weave.input v) (i+2) := by
  induction v generalizing i with
  | nil => contradiction
  | cons b v ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    rw [Weave.length,List.length_cons] at l
    have t : (letter b).length=8 := by cases b <;> rfl
    by_cases z : i<8
    · rw [initial _ _ (by omega)]
      rcases (show i=0 ∨ i=4 by omega) with rfl|rfl <;>
        cases b <;> simp [pair,letter]
    rw [show i+2=(letter b).length+(i-8+2) by omega,skip]
    exact ih _ (by omega) (by rw [Weave.length];omega)

theorem terminal {P : Word} {s : Weave.State} (g : P≠[]) (e : s.2≠[]) :
    ∃i,(chunk P s).length=i+12 ∧ pair (chunk P s) (i+2) := by
  obtain ⟨i,h,l⟩ := (taggedSecond g e).last
  exact ⟨(Weave.input s.2).length+i,by rw [chunk,List.length_append,h,Nat.add_assoc],
    by rw [chunk,Nat.add_assoc,skip];exact l⟩

end Rule30.Coupler.Gate
