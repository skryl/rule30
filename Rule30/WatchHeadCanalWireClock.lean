import Rule30.WatchHeadCanalWire

/-! The fixed clock reads the literal raw appendant at tick seven.
Every moving data tap agrees with the logical head at launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Fast (Top Clock)
open Compass.Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

theorem Release.toggle (r : Release) (n z j : Nat) :
    flip (r.place n z) (r.root n+↑j)=r.place n (z ^^^ 2^j) := by
  have p := Fork.switch (r.exposed n z) j
  funext i
  by_cases h : i<r.root n
  · rw [flip,trial,if_neg (by omega),r.western n _ i h,r.western n _ i h]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=r.root n+↑k := ⟨(i-r.root n).toNat,by omega⟩
  exact (p k).trans (r.exposed n _ k).symm

namespace Wire

def prog (p : Bool) : CTS.Program := ⟨3,by decide,fun i => if i.val=0 then [p] else []⟩
def goal (p : Bool) : Plan.Target := ⟨prog p,⟨2,by change 2<3;decide⟩,2,by decide,by
  intro i
  change (if i.val=0 then [p] else ([] : Word)).length≤2
  split <;> simp⟩
def source (p a b : Bool) := CTS.initial (prog p) [a,b]
def marked (p a b : Bool) := Halts CTS.next (goal p).marked (source p a b)

def first (p a : Bool) := if a then (if p then 385 else 257) else 3
def second (b : Bool) := if b then 8 else 24
def last (p b : Bool) := first p true+second b
def child (b : Bool) := if b then 19 else 17
def stamp (n : Nat) (b : Bool) := (if b then 1912025 else 1912038)+129*n

variable (n : Nat) (p a b : Bool)

theorem pins :
    flip (place n p a b) (root n+↑(37:Nat))=place n (!p) a b ∧
    flip (place n p a b) (root n+↑(33:Nat))=place n p (!a) b ∧
    flip (place n p a b) (root n+↑(27:Nat))=place n p a (!b) := by
  unfold place root
  rw [bed.toggle,bed.toggle,bed.toggle]
  have h : bits p a b ^^^ 2^37=bits (!p) a b ∧
      bits p a b ^^^ 2^33=bits p (!a) b ∧
      bits p a b ^^^ 2^27=bits p a (!b) := by
    cases p <;> cases a <;> cases b <;> decide +kernel
  rw [h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem upper : Top (place n p a b) (root n) (bits p a b) := bed.exposed n _

private theorem returns : Ray.walk (bits p a b) 8 >>> 36=bits p a b >>> 36 := by
  cases p <;> cases a <;> cases b <;> decide +kernel

def sender : Clock where
  x := place n p a b
  d := root n+36
  P := 8
  E := launch 0 [a,b]
  B := fun j => witness (site n) (root n+36) (2^(3+j))
  H := (upper n p a b).returns (k:=36) (returns p a b)
  L := by
    intro j
    have h := (bed.bottom n (bits p a b)).changed (root n+36) (3+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender n p a b).Loaded (prog p) := by
  have e : (List.ofFn fun i : Fin (Fast.raw (prog p)).length =>
      (Ray.walk (bits p a b) 7).testBit (37+i.val))=Fast.raw (prog p) := by
    cases p <;> cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ e
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(upper n p a b).run 7 (37+i.val)]
  change frame (place n p a b) 7 (root n+36+1+↑i.val)=_
  apply congrArg (frame (place n p a b) 7)
  omega

theorem observed :
    marked p a b ↔ ∃ i, (sender n p a b).RawReport [1,0,0] 2 i 0 :=
  (sender n p a b).rawObserver (p:=goal p) (w:=[a,b]) (loaded n p a b) rfl

theorem age : (sender n p a b).E=launch 0 [a,b] := rfl
theorem rate : (sender n p a b).P=8 := rfl
theorem actual : (sender n p a b).x=place n p a b := rfl

theorem locate (r j : Nat)
    (h : Ray.walk (bits p a b >>> j) (8*2^r)=(bits p a b >>> j) ^^^ 1) :
    (sender n p a b).tap r=root n+↑j := by
  have u : Top (sender n p a b).x (root n) (bits p a b) := upper n p a b
  exact (sender n p a b).locate (u.higher j) r h

theorem readAt (j t : Nat) :
    (sender n p a b).row t (root n+↑j)=(Ray.walk (bits p a b) (8*t)).testBit j :=
  (upper n p a b).run (8*t) j

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem literals :
    let c := sender n p a b
    c.tap 1=root n+↑(33:Nat) ∧ c.tap 4=root n+↑(27:Nat) ∧
    c.x (root n+↑(37:Nat))=p ∧ c.x (c.tap 1)=a ∧ c.x (c.tap 4)=b ∧
    run c.x 7 (root n+↑(37:Nat)+↑(7:Nat))=p := by
  have h := locate n p a b 1 33 (by cases p <;> cases a <;> cases b <;> decide +kernel)
  have q := locate n p a b 4 27 (by cases p <;> cases a <;> cases b <;> decide +kernel)
  refine ⟨h,q,?_⟩
  rw [actual,h,q,upper,upper,upper]
  have u := (upper n p a b).run 7 37
  rw [frame] at u
  rw [u]
  cases p <;> cases a <;> cases b <;> decide +kernel

theorem reads :
    let c := sender n p a b
    c.row 0 (c.tap 1)=a ∧ c.row (first p a) (c.tap 4)=b := by
  intro c
  unfold c
  rw [Clock.zero,(literals n p a b).2.2.2.1,(literals n p a b).2.1,readAt]
  cases p <;> cases a <;> cases b <;> decide +kernel

theorem finalTap : (sender n p true b).tap 7=root n+↑(child b) :=
  locate n p true b 7 (child b) (by cases p <;> cases b <;> decide +kernel)

theorem generated :
    let c := sender n p true b
    c.row (last p b) (c.tap 7)=p := by
  intro c
  unfold c
  rw [finalTap,readAt]
  cases p <;> cases b <;> decide +kernel

theorem birth :
    let c := sender n p true b
    c.row (first p true) (c.tap 7)=(p==b) := by
  intro c
  unfold c
  rw [finalTap,readAt]
  cases p <;> cases b <;> decide +kernel

end Wire
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
