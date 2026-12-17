import Rule30.TrackCrossedSource

/-! Physical output as a function of the stored variable-length
records. In a separate test, erase just one or both optional bits
at tick 284 and evolve the changed row for 868 ordinary ticks. -/
namespace Rule30.TrackCrossed
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (Holds view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def storedGroup (x : Row) (z : Int) :=
  [x (z+22)] ++ if x (z+82) then [true] else []
def current (x : Row) := storedGroup x 790 ++ storedGroup x 1623

theorem internal {x : Row} {a b : Mode} (g : Holds x 2464 (patch (letter a) (letter b))) :
    let y := held x a b
    let v := current y
    tapeY y=TrackKiln.ledger v ∧
    tapeX (view y 868)=Weave.input (Track.thin v) := by
  obtain ⟨_,_,_,_,l,r,_⟩ := contacts g
  have p (w : Row) (j : Int) (q : Mode) (h : middle w j=genStored q) :
      storedGroup w j=group q := by
    simp only [middle,genStored,Prod.mk.injEq] at h
    rw [storedGroup,h.2.1,h.2.2.2,group]
  have e : current (held x a b)=incoming a b := by
    rw [current,p _ _ _ l,p _ _ _ r,incoming]
  dsimp only
  rw [e]
  exact assemblies g

def option (a f : Bool) : Mode := if a then (if f then 1 else 4) else 0

def reset (x : Row) (f g : Bool) (j : Int) :=
  if (j=588 ∧ f=false) ∨ (j=1421 ∧ g=false) then false else x j

def pairAt (x : Row) := (x 378,x 590,x 1099,x 1311)

theorem choices (a f : Bool) :
    letter (option a f)=a ∧ extra (option a f)=(a && f) ∧
    (option a f).val≠2 ∧ (option a f).val≠3 ∧
    ((option a f).val=4 ↔ a=true ∧ f=false) := by
  decide +revert +kernel

theorem fresh {x : Row} {a b : Bool} (g : Holds x 2464 (patch a b)) :
    middle (view x 284) 790=(!a,a,false,a) ∧
    middle (view x 284) 1623=(!b,b,false,b) := by
  have t (c : Bool) : letter (ordinary c)=c := by cases c <;> rfl
  have u (c : Bool) : genStored (ordinary c)=(!c,c,false,c) := by cases c <;> rfl
  obtain ⟨_,_,_,_,p,q,_⟩ := contacts (x:=x) (a:=ordinary a) (b:=ordinary b)
    (by rw [t,t];exact g)
  rw [(unedited ..).1,u] at p q
  exact ⟨p,q⟩

theorem late {x : Row} {a b : Bool} (g : Holds x 2464 (patch a b)) (f h : Bool) :
    held x (option a f) (option b h)=fun j => reset (run x 284) f h (j-284) := by
  have early (y : Row) (n z : Nat)
      (u : (option a f).val≠n) (v : (option b h).val≠n) :
      touch y (option a f) (option b h) n z=y := by
    funext j
    simp [touch,u,v]
  rw [held,copied,written,early _ 2 _ (choices ..).2.2.1 (choices ..).2.2.1,
    early _ 3 _ (choices ..).2.2.2.1 (choices ..).2.2.2.1,
    ←TrackBrake.again,←TrackBrake.again]
  obtain ⟨p,q⟩ := fresh g
  simp only [middle,Prod.mk.injEq] at p q
  have u : run x 284 588=a := p.2.2.2
  have v : run x 284 1421=b := q.2.2.2
  funext j
  change touch (view x 284) (option a f) (option b h) 4 872 j=_
  unfold touch reset
  by_cases s : j=872
  · subst j
    change (run x 284 588 ^^ _)=if _ then _ else run x 284 588
    rw [u]
    cases a <;> cases f <;> simp [option] <;> rfl
  by_cases r : j=1705
  · subst j
    change (run x 284 1421 ^^ _)=if _ then _ else run x 284 1421
    rw [v]
    cases b <;> cases h <;> simp [option] <;> rfl
  rw [decide_eq_false (by omega : ¬j=↑(872:Nat)),decide_eq_false (by omega : ¬j=↑(872+833:Nat)),if_neg (by omega)]
  simp only [Bool.and_false,Bool.or_false,Bool.xor_false]
  rfl

theorem translate (x : Row) (t : Nat) (j : Int) :
    view (fun i => x (i-284)) t j=run x t (j-284-t) := by
  change view (fun i => x (i-284)) t j=view x t (j-284)
  have e := TrackBrake.cone (x:=fun i => x (i-284)) (y:=x) (a:=284) (j:=j-284) (t:=t)
    (fun i _ _ => by dsimp only;rw [show 284+i-284=i by omega])
  rwa [show 284+(j-284)=j by omega] at e

theorem joint_read {x : Row} {a b : Bool} (g : Holds x 2464 (patch a b)) (f h : Bool) :
    let y := run x 284
    let u := reset y f h
    (y 528,y 588,y 1361,y 1421)=(a,a,b,b) ∧
    pairAt (run u 868)=(!a,a,(a && f) && !b,b && ((a && f) || (b && h))) := by
  have u := fresh g
  obtain ⟨_,_,_,_,_,_,r⟩ := contacts (x:=x) (a:=option a f) (b:=option b h)
    (by rw [(choices ..).1,(choices ..).1];exact g)
  rw [received,late g f h,output,translate,translate,translate,translate,
    genLast,(choices ..).1,(choices ..).1,(choices ..).2.1,(choices ..).2.1] at r
  have p := u.1
  have q := u.2
  simp only [middle,Prod.mk.injEq] at p q
  refine ⟨?_,r⟩
  rw [show run x 284 528=a from p.2.1,show run x 284 588=a from p.2.2.2,
     show run x 284 1361=b from q.2.1,show run x 284 1421=b from q.2.2.2]

end Rule30.TrackCrossed
