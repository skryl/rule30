import Rule30.TransitBracketEmbed

/-!
Use the two extra unmarked positions before a simulated symbol.
The first writes one when activated, and the second always erases.
The trailing zeros select the phase that consumes the new one.
-/
namespace Rule30.Transit.Bracket.Four
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (Target)
open Pulse (Word)
open Queue.Filter (Mark)
open Pilot (reaches)
open Short (word appended)
open CTS (Config next)

theorem other (p : Target) (q : Fin p.prog.size) (i : Fin 4) (h : i.val≠2) :
    slot p q i≠(expand p).mark := by
  intro e
  have f : q.val*4+i.val=p.mark.val*4+2 := congrArg Fin.val e
  have := i.isLt;omega

theorem home (p : Target) :
    Bell.phase (expand p) 0=slot p ⟨0,p.prog.positive⟩ 0 ∧
    Bell.phase (expand p) 1=slot p ⟨0,p.prog.positive⟩ 1 := by
  have a : 1<(expand p).prog.size := by
    change 1<p.prog.size*4
    have := p.prog.positive;omega
  exact ⟨Fin.ext (Nat.zero_mod _),Fin.ext (Nat.mod_eq_of_lt a)⟩

theorem extra (p : Target) (q : Fin p.prog.size) :
    (expand p).prog.rules (slot p q 0)=[true] ∧
    (expand p).prog.rules (slot p q 1)=[] := by
  change write p _=[true] ∧ write p _=[]
  rw [write,write,show (slot p q 0).val=q.val*4+0 from rfl,
    show (slot p q 1).val=q.val*4+1 from rfl]
  rw [if_pos (by omega),if_neg (by omega),if_neg (by omega)]

theorem lateSilent (p : Target) (q : Fin p.prog.size) :
    ¬Halts next (expand p).marked (place p q 0 [true]) := by
  have g : next (place p q 0 [true])=place p q 1 [true] := by
    rw [place,consume,(slots p q).1,Target.emit,(extra p q).1];rfl
  have r : next (place p q 1 [true])=place p q 2 [] := by
    rw [place,consume,(slots p q).2.1,Target.emit,(extra p q).2];rfl
  rintro ⟨t,h⟩
  cases t with
  | zero => exact other p q 0 (by decide) h.1
  | succ t =>
    rw [iterateSource,g] at h
    cases t with
    | zero => exact other p q 1 (by decide) h.1
    | succ t =>
      rw [iterateSource,r] at h
      exact Queue.silent (p:=expand p) (c:=place p q 2 []) rfl t h

theorem generated (p : Target) (n : Nat) (a : Bell.phase (expand p) (2+n)=(expand p).mark) :
    ¬Mark (expand p) (word false true n) ∧
    ∀ b, Mark (expand p) (word true b n) ∧ ¬Mark (expand p) (word true b (n+2)) := by
  obtain ⟨u,v⟩ := home p
  have s := other p ⟨0,p.prog.positive⟩ 0 (by decide)
  have t := other p ⟨0,p.prog.positive⟩ 1 (by decide)
  have k (a b : Bool) (j : Nat) := Short.after (expand p) a b j (by rwa [u]) (by rwa [v])
  have x : appended (expand p) 0 true=[true] := by
    rw [appended,u,(extra p _).1];rfl
  have y (b : Bool) : appended (expand p) 1 b=[] := by
    rw [appended,v,(extra p _).2];cases b <;> rfl
  have back (j : Nat) :
      Bell.phase (expand p) (j+1)=(expand p).inc (Bell.phase (expand p) j) :=
    (Fin.ext (Nat.mod_add_mod ..)).symm
  have r : Bell.phase (expand p) (2+(n+2))=slot p (p.inc p.mark) 0 := by
    rw [show 2+(n+2)=2+n+1+1 by omega,back,back,a]
    change (expand p).inc ((expand p).inc (slot p p.mark 2))=_
    rw [(slots p p.mark).2.2.1,(slots p p.mark).2.2.2]
  constructor
  · rw [k,y,List.append_nil]
    rintro ⟨j,h⟩
    exact Queue.silent (p:=expand p) (c:=⟨Bell.phase (expand p) (2+n),[]⟩) rfl j h
  intro b
  rw [k,k,x,y,List.append_nil,reaches,reaches,a,r]
  exact ⟨⟨0,rfl,rfl⟩,lateSilent p _⟩

end Rule30.Transit.Bracket.Four