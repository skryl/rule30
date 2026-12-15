import Rule30.WatchHeadCanalDockEchoCycle

/-! One layout for odd and even lengths. The four input types
differ only by the number of original trials and their bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

def tape (n : Nat) (a b c : Bool) := [true,a,false,b,false,c]++zeros (2*n)

inductive Family (n : Nat) : Word → Prop
  | one : Family n [true]
  | three (a : Bool) : Family n [true,a,false]
  | five (a b : Bool) : Family n [true,a,false,b,false]
  | many (a b c : Bool) : Family n (tape n a b c)

variable {w v : Word} {j n : Nat}

theorem blank (n : Nat) : tape n false false false=quiet n := by
  rw [quiet,line,show 2*(n+2)+1=2*n+1+1+1+1+1 by omega]
  rfl

theorem width (h : Family n w) : w.length≤span n := by
  cases h <;> simp [tape,zeros,span] <;> omega

theorem limit (h : j<3) (n : Nat) : 2*j+1<span n := by unfold span;omega

theorem classify (h : Family n w) : w=quiet n ∨
    ∃ j, j<3 ∧ ∃ v, w=prior j++v ∧ v.head?.getD true=true := by
  cases h with
  | one => exact .inr ⟨0,by decide,[],rfl,rfl⟩
  | three a =>
    cases a
    · exact .inr ⟨1,by decide,[],rfl,rfl⟩
    exact .inr ⟨0,by decide,[true,false],rfl,rfl⟩
  | five a b =>
    cases a
    · cases b
      · exact .inr ⟨2,by decide,[],rfl,rfl⟩
      exact .inr ⟨1,by decide,[true,false],rfl,rfl⟩
    exact .inr ⟨0,by decide,[true,false,b,false],rfl,rfl⟩
  | many a b c =>
    cases a
    · cases b
      · cases c
        · exact .inl (blank n)
        exact .inr ⟨2,by decide,true::zeros (2*n),rfl,rfl⟩
      exact .inr ⟨1,by decide,true::false::c::zeros (2*n),rfl,rfl⟩
    exact .inr ⟨0,by decide,true::false::b::false::c::zeros (2*n),rfl,rfl⟩

theorem inspected (h : Family n w) (l : j<3) (e : w=prior j++v) :
    Trial Three.deck (span n) w j v ∧
    Tag.sample (run (board Three.deck (span n) w) (tick w.length+offset j))=
      some (address j,v.head?.getD true) := by
  have p := Three.covered j l
  exact ⟨trialAt p (width h) (limit l n) e,(labelled Tag.three p l (width h) (limit l n) e).1⟩

theorem works (h : Family n w) :
    let x := (code Three.deck (span n)).row w
    (detector.eventually x ↔ Halts CTS.next goal.marked (source w)) ∧
    (detector.eventually x ↔ ∃ i, (sender Three.deck (span n) w).RawReport
      (Fast.shape prog) 1 i 0) ∧ (detector.eventually x ↔ w≠quiet n) := by
  intro x
  have e : detector.eventually x ↔ marked w := by
    rcases classify h with f|⟨i,l,v,p,r⟩
    · subst w
      exact iff_of_false (fun ⟨t,g⟩ => dark _ _ t g) (negative _)
    have b := accepted (Three.covered i l) (width h) (limit l n) p r
    exact iff_of_true b.2.1 b.1
  refine ⟨e,e.trans (observed _ _ _),e.trans ?_⟩
  constructor
  · exact fun p g => negative n (g ▸ p)
  intro g
  rcases classify h with f|⟨i,l,v,p,r⟩
  · contradiction
  exact (accepted (Three.covered i l) (width h) (limit l n) p r).1

theorem early (h : Family n w) (l : j<3) (e : w=prior j++v) (a : v.head?.getD true=true) :
    let y := board Three.deck (span n) w
    let t := tick w.length+offset j
    (∀ i<t, ¬detector.fires (run y i)) ∧ detector.fires (run y t) ∧
    ∀ i≤t, Tag.read (run y i)=if tick w.length≤i then Tag.due (i-tick w.length) else 0 := by
  have p := Three.covered j l
  have u := limit l n
  have b := accepted p (width h) u e a
  exact ⟨b.2.2.1,b.2.2.2,(labelled Tag.three p l (width h) u e).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
