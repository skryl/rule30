import Rule30.WatchHeadCanalRefrainSource

/-! Every launch runs through the same loaded Binary clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Fast (Top Clock)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (a : Bool)

theorem upper : Top (place n a) (root n) (bits a) := bed.exposed n _

private theorem returns : Ray.walk (bits a) 2 >>> 38=bits a >>> 38 := by
  cases a <;> decide +kernel

def sender : Clock where
  x := place n a
  d := root n+38
  P := 2
  E := Binary.age 0 [a]
  B := fun j => witness (site n) (root n+38) (2^(1+j))
  H := (upper n a).returns (k:=38) (returns a)
  L := by
    intro j
    have h := (bed.bottom n (bits a)).changed (root n+38) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : Binary.Loaded (sender n a) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (bits a).testBit (38+i.val))=Fast.raw program := by
    cases a <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←upper n a]
  change place n a (root n+38+↑i.val)=_
  congr 1;omega

theorem actual : (sender n a).x=place n a := rfl

theorem locate (r j : Nat)
    (h : Ray.walk (bits a >>> j) (2*2^r)=(bits a >>> j) ^^^ 1) :
    (sender n a).tap r=root n+↑j := by
  have u : Top (sender n a).x (root n) (bits a) := upper n a
  exact (sender n a).locate (u.higher j) r h

theorem readAt (j t : Nat) :
    (sender n a).row t (root n+↑j)=(Ray.walk (bits a) (2*t)).testBit j :=
  (upper n a).run (2*t) j

theorem input :
    (sender n a).tap 1=root n+↑(32:Nat) ∧ place n a ((sender n a).tap 1)=a := by
  rw [locate n a 1 32 (by cases a <;> decide +kernel),upper]
  exact ⟨rfl,by cases a <;> decide +kernel⟩

theorem command (k : Nat) :
    let c := sender n true
    let i := Binary.elapsed program [true] k
    let j := Binary.elapsed program [true] (k+1)
    let s := current true k
    Binary.State c s i ∧ Binary.parse c 4 (c.row i) k s.tape=true ∧
    i<j ∧ (∀d,Binary.Move c [4] (c.row i) d ↔ i+d=j) ∧
    Binary.State c (current true (k+1)) j := by
  obtain ⟨p,q,t,u,m,h,v⟩ := Binary.move (loaded n true) rfl (active (k+1))
  dsimp only
  unfold current
  rw [Flare.Focus.Path.successor,←h]
  refine ⟨p,q,by omega,?_,v⟩
  intro d
  exact (m d).trans (Nat.add_left_cancel_iff.symm)

theorem train (k : Nat) :
    let c := sender n true
    let i := Binary.elapsed program [true] (1+4*k)
    Binary.parse c 4 (c.row i) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true := by
  have h := (command n (1+4*k)).2.1
  rw [(aligned k).1,ready,Siren.rawTrain]
    at h
  exact h

theorem controlDone :
    let c := sender n false
    Binary.parse c 4 (c.row 3) 1 []=true ∧ (current false 1).tape=[] := by
  have l : Flare.Focus.Path.live program [false] 1 := by
    intro i u
    have : i=0 := by omega
    subst i
    exact List.cons_ne_nil _ _
  obtain ⟨_,e,f⟩ := Binary.reaches (c:=sender n false) rfl l
  exact ⟨(Binary.parsed _ e f 1 []).mpr ⟨rfl,rfl⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
