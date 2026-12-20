import Rule30.BobbinLogicReturnCallsAgesDirectPrismOrbit

/-! A common pair of controls must connect both sets of ten-phase
prefixes and survive a replay with no supplied phases. This necessary
condition does not constrain the middle output. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Orbit
open Drift (Sends)
open Action (act below rep)
open Tail.Clock (Key keyDigit firstGroup secondGroup)
set_option Elab.async false

variable {m t s : Tape} {b : Bool}

def linked (b : Bool) (m t : Tape) (g : Front.Entry) :=
  ∃x p, (Front.lift b g).1=x++[p] ∧ act t (act m x)=g.1

theorem prefixPath (g : Front.Entry) (a : Tape)
    (h : act t (act m (act (units (digit b)) (3::(g.1++a))))=g.1++(a++[3])) :
    linked b m t g := by
  have l : (Front.lift b g).1.length=g.1.length+1 := by
    rw [Front.lift]
    simp [Action.length]
  obtain ⟨x,p,w,r⟩ := Action.split l
  refine ⟨x,p,w,?_⟩
  change act (units (digit b)) (3::g.1)=_ at w
  rw [←List.cons_append,Action.extend,w,List.append_assoc,Action.extend,Action.extend] at h
  have z := congrArg (List.take g.1.length) h
  have k : (act t (act m x)).length=g.1.length := by
    rw [Action.length,Action.length,r]
  rw [List.take_left,←k,List.take_left] at z
  exact z

theorem branches (h : Key b m t) :
    (keyDigit b+root m+root t=3 ∧ ∃g∈firstGroup,linked b m t g) ∨
    (keyDigit b+root m+root t=4 ∧ ∃g∈secondGroup,linked b m t g) := by
  obtain ⟨s,x,y,d,k,j,_,z,_⟩ := h
  rw [←j,←d.1] at z
  have f : Tail.Clock.first (s++[3])=keyDigit b+root m+root t := by
    have e : (send 3 (units (digit b))).write=keyDigit b := by cases b <;> rfl
    rw [←z,act,act,act,e,Action.translate m,Action.translate t]
    rfl
  obtain ⟨r,w,a,u,_⟩ := Tail.Clock.includes (n:=10)
    (Tail.Clock.entering (Tail.Pulse.head d k))
  rw [u,List.append_assoc] at f z
  rw [Tail.Clock.eight,List.mem_append] at w
  have l := prefixPath r a z
  rcases w with w|w
  · exact Or.inl ⟨f.symm.trans (Tail.Clock.groupFirst r w _),r,w,l⟩
  exact Or.inr ⟨f.symm.trans (Tail.Clock.groupSecond r w _),r,w,l⟩

theorem screened (h : ∀b,Key b m t) :
    root m+root t=4 ∧ (∃g∈firstGroup,linked false m t g) ∧
    (∃g∈secondGroup,linked true m t g) ∧
    ∀b n,test n (start b (spell (root m) (image m)) (spell (root t) (image t)))=true := by
  have a := branches (h false)
  have b := branches (h true)
  have c : ∀i j : Digit,
      (keyDigit false+i+j=3 ∨ keyDigit false+i+j=4) →
      (keyDigit true+i+j=3 ∨ keyDigit true+i+j=4) →
      i+j=4 ∧ keyDigit false+i+j≠4 ∧ keyDigit true+i+j≠3 := by decide
  obtain ⟨r,p,q⟩ := c (root m) (root t) (a.imp And.left And.left) (b.imp And.left And.left)
  refine ⟨r,(a.resolve_right (fun e => p e.1)).2,(b.resolve_left (fun e => q e.1)).2,?_⟩
  intro i n
  obtain ⟨s,x,y,d,k,g,v,z,_⟩ := h i
  have j : path (start i m t) (3::s) := ⟨x,y,d,k,g,v,congrArg (List.cons 3) z⟩
  exact passes (replace j (rewriteAs rfl) (rewriteAs rfl)) n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Orbit
