import Rule30.CyclicScanHornRefeedFlow

/-! The stored 1000 or 0000 reaches the true head. Its first bit on site five generates the next 0100 or silence on site seven, one ordinary source step later. Both writes admit independent reassignment. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open Symbol

variable {x : Row} {p q j : Nat} {a : Bool}

theorem Dock.words (g : Dock x p q j a) :
    pending x=bits (H a) ∧ payload x=result a ∧ emitted x=bits (if a then right else zero) := by
  obtain ⟨h,k,l,m⟩ := g.read
  rw [pending,payload,emitted,h,k,l,m]
  cases a <;> decide

theorem causal (g : Ready x p q a true) (u v : Bool) :
    inlet x 7=a ∧ oneEdit x u 7=u ∧ readAt x p q u 5=u ∧ readAt x p q u 7=true ∧
      outlet x p q u 7=readAt x p q u 5 ∧ twoEdits x p q u v 7=v ∧
      (∀i,i≠7 → oneEdit x u i=inlet x i ∧ twoEdits x p q u v i=outlet x p q u i) := by
  have h := interval p q
  have w := (firstReady g u).storedRead (Nat.le_refl _) h.1 h.2.1
  refine ⟨(inputReady g).read.1,(firstReady g u).read.1,w.1,w.2.1,
    ((generated g u).read.1).trans w.1.symm,(secondReady g u v).read.1,?_⟩
  exact fun _ t => ⟨(untouched _ _).2 _ t,(untouched _ _).2 _ t⟩

theorem pendingInput (g : Ready x p q a true) (u : Bool) :
    (stateAt p q a 2).tape=inFront p q ++ pending (inlet x) ∧
    (stateAt p q u 2).tape=inFront p q ++ pending (oneEdit x u) ∧
    hWord (readAt x p q u)=pending (oneEdit x u) ∧
    (source (input p q u true) (4*second p q)).tape=readAt x p q u 5::backlog p q := by
  have h := interval p q
  have w := (firstReady g u).storedRead (Nat.le_refl _) h.1 h.2.1
  rw [(inputReady g).words.1,(firstReady g u).words.1,atFirst,atFirst,(sourceRead p q u).1]
  exact ⟨rfl,rfl,w.2.2,by rw [show readAt x p q u 5=u from w.1]⟩

theorem newWrite (g : Ready x p q a true) (u v : Bool) :
    (CTS.next (source (input p q u true) (4*second p q))).tape=
      backlog p q ++ payload (run (readAt x p q u) period) ∧
    (stateAt p q v (second p q)).tape=backlog p q ++ payload (twoEdits x p q u v) ∧
    payload (outlet x p q u)=result u ∧ payload (twoEdits x p q u v)=result v := by
  rw [←transmitted,emits,(generated g u).words.2.1,(secondReady g u v).words.2.1,atLast]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.CyclicScan.Horn.Refeed
