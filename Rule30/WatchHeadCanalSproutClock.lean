import Rule30.WatchHeadCanalSprout

/-! All three input letters are literal moving taps. The fourth
one is written by the second command and survives a skipped third. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Fast (Top Clock)
open Compass.Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def first (a : Bool) := if a then 1 else 3
def second (b : Bool) := if b then 3080 else 24
def writer (a : Bool) := 2*first a
def born (a : Bool) := first a+3080
def fresh (a : Bool) := 2*born a
def hit (a : Bool) := born a+192
def trigger (a : Bool) := 2*hit a
def stamp (n : Nat) (a : Bool) := (if a then 3411718 else 3411939)+129*n

variable (n : Nat) (a b c : Bool)

theorem pins :
    flip (place n a b c) (root n+↑(42:Nat))=place n (!a) b c ∧
    flip (place n a b c) (root n+↑(35:Nat))=place n a (!b) c ∧
    flip (place n a b c) (root n+↑(30:Nat))=place n a b (!c) := by
  unfold place root
  rw [bed.toggle,bed.toggle,bed.toggle]
  have h : bits a b c ^^^ 2^42=bits (!a) b c ∧
      bits a b c ^^^ 2^35=bits a (!b) c ∧
      bits a b c ^^^ 2^30=bits a b (!c) := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  rw [h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem upper : Top (place n a b c) (root n) (bits a b c) := bed.exposed n _

private theorem returns : Ray.walk (bits a b c) 2 >>> 44=bits a b c >>> 44 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def sender : Clock where
  x := place n a b c
  d := root n+44
  P := 2
  E := launch 0 [a,b,c]
  B := fun j => witness (site n) (root n+44) (2^(1+j))
  H := (upper n a b c).returns (k:=44) (returns a b c)
  L := by
    intro j
    have h := (bed.bottom n (bits a b c)).changed (root n+44) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender n a b c).Loaded prog := by
  have e : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk (bits a b c) 1).testBit (45+i.val))=Fast.raw prog := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  apply Eq.trans _ e
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(upper n a b c).run 1 (45+i.val)]
  change frame (place n a b c) 1 (root n+44+1+↑i.val)=_
  apply congrArg (frame (place n a b c) 1)
  omega

theorem observed :
    marked a b c ↔ ∃ i, (sender n a b c).RawReport [0,1,8,0] 3 i 0 :=
  (sender n a b c).rawObserver (p:=goal) (w:=[a,b,c]) (loaded n a b c) rfl

theorem age : (sender n a b c).E=launch 0 [a,b,c] := rfl
theorem rate : (sender n a b c).P=2 := rfl
theorem actual : (sender n a b c).x=place n a b c := rfl

theorem locate (r j : Nat)
    (h : Ray.walk (bits a b c >>> j) (2*2^r)=(bits a b c >>> j) ^^^ 1) :
    (sender n a b c).tap r=root n+↑j := by
  have u : Top (sender n a b c).x (root n) (bits a b c) := upper n a b c
  exact (sender n a b c).locate (u.higher j) r h

theorem readAt (j t : Nat) :
    (sender n a b c).row t (root n+↑j)=(Ray.walk (bits a b c) (2*t)).testBit j :=
  (upper n a b c).run (2*t) j

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem literals :
    let x := sender n a b c
    x.tap 1=root n+↑(42:Nat) ∧ x.tap 4=root n+↑(35:Nat) ∧ x.tap 7=root n+↑(30:Nat) ∧
    x.x (x.tap 1)=a ∧ x.x (x.tap 4)=b ∧ x.x (x.tap 7)=c := by
  have h := locate n a b c 1 42 (by cases a <;> cases b <;> cases c <;> decide +kernel)
  have q := locate n a b c 4 35 (by cases a <;> cases b <;> cases c <;> decide +kernel)
  have v := locate n a b c 7 30 (by cases a <;> cases b <;> cases c <;> decide +kernel)
  refine ⟨h,q,v,?_⟩
  rw [actual,h,q,v,upper,upper,upper]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem reads :
    let x := sender n a b c
    x.row 0 (x.tap 1)=a ∧ x.row (first a) (x.tap 4)=b ∧
    x.row (first a+second b) (x.tap 7)=c := by
  intro x
  unfold x
  have h := literals n a b c
  rw [Clock.zero,h.2.2.2.1,h.2.1,h.2.2.1,readAt,readAt]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem finalTap : (sender n a true false).tap 10=root n+↑(20:Nat) :=
  locate n a true false 10 20 (by cases a <;> decide +kernel)

theorem generated :
    let x := sender n a true false
    x.row 0 (x.tap 10)=false ∧ x.row (born a) (x.tap 10)=true ∧
    x.row (hit a) (x.tap 10)=true := by
  intro x
  unfold x
  rw [finalTap,readAt,readAt,readAt]
  cases a <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
