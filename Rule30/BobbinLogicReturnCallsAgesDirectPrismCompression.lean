import Rule30.BobbinLogicReturnCallsAgesDirectPrismCombined

/-! Every neutral store may be erased in this test, even if its contents
change. A successful pair of autonomous pops therefore requires one
control word connecting one pair among fifteen fixed pairs of paths. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Combined
open Action (act below)
open Drift (Sends)
open Tail.Clock (keyDigit firstGroup secondGroup)
set_option Elab.async false
set_option maxRecDepth 12000

def works (b : Bool) (c : Tape) :=
  ∃s x,Sends (3::s) (units (digit b)) x [] ∧ Sends x (units 5) x unitWord ∧
    act c x=s++[3]

variable {s x h v t m c u : Tape} {b : Bool}

theorem iffOutput : works b c ↔ ∃n v,output n (start b c)=some v := by
  constructor
  · rintro ⟨r,y,a,d,g⟩
    exact ⟨(List.cons 3 r : Tape).length,below c y,exactReplay.mpr
      ⟨3::r,rfl,y,a,d,congrArg (List.cons 3) g,rfl⟩⟩
  rintro ⟨n,w,k⟩
  obtain ⟨r,_,y,a,d,g,_⟩ := exactReplay.mp k
  cases r with
  | nil =>
    have e : units (digit b)=[] := a.2
    cases b <;> contradiction
  | cons p r =>
    have j : (3:Digit)=p := (List.cons.inj g).1
    subst p
    exact ⟨r,y,a,d,(List.cons.inj g).2⟩

/-- At the same checkpoints, erasing a neutral word also erases its
descendants. Neither entrance phases nor exits are changed. -/
theorem withoutStore (q : act m x=h) (r : act v h=h) :
    act (m++v++t) x=act (m++t) x ∧
    below (m++v++t) x=below m x++below v h++below t h := by
  rw [Action.below.product,Action.below.product,Action.append,Action.append,
    Action.append,q,r]
  exact ⟨rfl,rfl⟩

theorem erase (a : Sends (3::s) (units (digit b)) x [])
    (d : Sends x (units 5) x unitWord) (q : act m x=h) (r : act v h=h)
    (e : act (m++v++t) x=s++[3]) : works b (m++t) := by
  exact ⟨s,x,a,d,(withoutStore q r).1.symm.trans e⟩

theorem forTail (k : Tail.Clock.Key b m t) : works b (m++t) := by
  obtain ⟨s,x,h,a,d,q,_,e,_⟩ := k
  refine ⟨s,x,a,d,?_⟩
  rw [Action.append,q,e]

theorem examplePair (f : Bool → Tape) (b : Bool) : works b (controller f) := by
  exact ⟨(A b).tail,X b,by cases b <;> exact head _,bulk b,(adapt b f).1⟩

theorem normalize (j : works b c) (e : Same u c) : works b u := by
  obtain ⟨r,y,a,d,f⟩ := j
  exact ⟨r,y,a,d,(Normal.same e y).trans f⟩

def linked (b : Bool) (c : Tape) (g : Front.Entry) :=
  ∃x p,(Front.lift b g).1=x++[p] ∧ act c x=g.1

theorem branches (j : works b c) :
    (keyDigit b+root c=3 ∧ ∃g∈firstGroup,linked b c g) ∨
    (keyDigit b+root c=4 ∧ ∃g∈secondGroup,linked b c g) := by
  obtain ⟨s,x,a,d,e⟩ := j
  rw [←a.1] at e
  have f : Tail.Clock.first (s++[3])=keyDigit b+root c := by
    have z : (send 3 (units (digit b))).write=keyDigit b := by cases b <;> rfl
    rw [←e,act,act,z,Action.translate c]
    rfl
  obtain ⟨r,w,y,u,_⟩ := Tail.Clock.includes (n:=10)
    (Tail.Clock.entering (Tail.Pulse.head a d))
  rw [u,List.append_assoc] at f e
  rw [Tail.Clock.eight,List.mem_append] at w
  have l : linked b c r := by
    obtain ⟨i,p,g,z⟩ := Orbit.prefixPath (b:=b) (t:=[]) (m:=c) r y
      (by rw [Action.none,e])
    exact ⟨i,p,g,by rwa [Action.none] at z⟩
  rcases w with w|w
  · exact Or.inl ⟨f.symm.trans (Tail.Clock.groupFirst r w _),r,w,l⟩
  exact Or.inr ⟨f.symm.trans (Tail.Clock.groupSecond r w _),r,w,l⟩

theorem screened (j : ∀b,works b c) :
    root c=4 ∧ (∃g∈firstGroup,linked false (spell 4 (image c)) g) ∧
    (∃g∈secondGroup,linked true (spell 4 (image c)) g) ∧
    ∀b n,test n (start b (spell 4 (image c)))=true := by
  have r : root c=4 := by
    have a := branches (j false)
    have d := branches (j true)
    exact (show ∀i : Digit,(keyDigit false+i=3 ∨ keyDigit false+i=4) →
        (keyDigit true+i=3 ∨ keyDigit true+i=4) → i=4 by decide)
        _ (a.imp And.left And.left) (d.imp And.left And.left)
  have v := fun b => normalize (j b) (rewriteAs r)
  have z : root (spell 4 (image c))=4 := by rw [root,spells]
  have a := branches (v false)
  have d := branches (v true)
  rw [z] at a d
  refine ⟨r,(a.resolve_right (fun e => absurd e.1 (by decide))).2,
    (d.resolve_left (fun e => absurd e.1 (by decide))).2,?_⟩
  intro b n
  obtain ⟨w,y,q,f,e⟩ := v b
  exact passes (v:=below (spell 4 (image c)) y) (s:=3::w)
    ⟨y,q,f,congrArg (List.cons 3) e,rfl⟩ n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Combined
