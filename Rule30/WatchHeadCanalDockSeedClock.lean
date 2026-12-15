import Rule30.WatchHeadCanalDockSeedQuiet

/-! The first unmarked command appends a 1 or makes a short
deletion. Both possibilities end exactly at the first aperture. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)
open Fast (Top Clock)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def prog : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true] else []⟩
def goal : Plan.Target := ⟨prog,⟨1,by decide⟩,2,by decide,by
  intro i
  change (if i.val=0 then [true] else ([] : Word)).length≤2
  split <;> decide⟩
def source (w : Word) := CTS.initial prog w
def marked (w : Word) := Halts CTS.next goal.marked (source w)

def root (w : Word) := pivot w+9

def sender (w : Word) : Clock where
  x := board w
  d := root w
  P := 2
  E := launch 0 w
  B := fun j => witness (startAt w) (root w) (2^(1+j))
  H := by
    intro i h
    exact (header w).returns (k:=0) (P:=2) (by decide +kernel) i
      (by unfold root at h;omega)
  L := by
    intro j
    have h := (left w).changed (root w) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded (w : Word) : (sender w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk 11 1).testBit (3+i.val))=Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(header w).run 1 (3+i.val)]
  change frame (board w) 1 (root w+1+↑i.val)=_
  apply congrArg (frame (board w) 1)
  unfold root
  omega

theorem observed (w : Word) : marked w ↔ ∃ i, (sender w).RawReport (Fast.shape prog) 1 i 0 :=
  (sender w).rawObserver (p:=goal) (w:=w) (loaded w) rfl

def first (a : Bool) (v : Word) := cost prog 0 a v
def tape (a : Bool) (v : Word) := v++(if a then [true] else [])
def value (a : Bool) (v : Word) := (tape a v).head?.getD false

variable (a : Bool) (v : Word)

theorem join : age (a::v)+2*first a v=2*launch 3 (tape a v) := by
  unfold age first
  rw [←Nat.mul_add,(Queue.crossed prog 0 a v).2]
  rfl

theorem alignment : pivot (a::v)= -↑(2*first a v:Nat) := by
  rw [pivot,displacement,List.tail_cons,List.head?_cons,Option.getD_some,List.length_cons,
    Nat.mul_succ,Nat.pow_add,age,formula,body,first,cost,skip,Queue.limit]
  cases a <;> simp [Bool.toNat,production,prog,phase,body,Nat.pow_add] <;> omega

theorem issued :
    let x := sender (a::v)
    let t := first a v
    let s := CTS.next (source (a::v))
    x.RawMove (Fast.shape prog) (x.row 0) t ∧
    x.State s t ∧ s.tape=tape a v ∧ s.phase=goal.mark ∧
    (x.Mark 2 1 (x.row t) ↔ value a v=true) := by
  intro x t s
  have g : x.Loaded prog := loaded _
  have f : x.E=launch 0 (a::v) := rfl
  have m : x.RawMove (Fast.shape prog) (x.row 0) t :=
    (x.rawMove g (n:=0) f _).mpr rfl
  have p := ((x.rawTransition g (x.start f)).2 _ m).2
  rw [Nat.zero_add] at p
  have h : s.tape=tape a v := by
    cases a
    · rw [tape,if_neg (by decide),List.append_nil];rfl
    rfl
  have q : s.phase=goal.mark := rfl
  refine ⟨m,p,h,q,(x.mark (p:=goal) p).symm.trans ?_⟩
  change goal.marked s ↔ _
  rw [Plan.Target.marked,h,value]
  cases tape a v <;> simp [q]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
