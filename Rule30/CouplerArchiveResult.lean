import Rule30.CouplerArchiveAge

/-! KEEP supports arbitrarily many different ages on one orbit
alongside three recoverable data bits, including with arbitrary
initial data east of the fifty-cell installation. -/
namespace Rule30.Coupler.Archive
open Center.Reverse (word short crop tail)
open Center (word_bit)
open MovingReel.March (station position)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Watched.Control.Motion.Vault.Ray (hop hop_bit nextWidth)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option Elab.async false

variable {x y : Row} {i j : Int} {k m n t u v p : Nat}

variable {a b c d e f : Bool} {r s : Nat}

def Ready (x : Row) (a b c : Bool) :=
  Drive.West x Triple.loop ∧ Echo.Has x (Triple.source a b c)

def frame (x : Row) (n : Nat) := station x (5+2*n)

theorem literal (a b c : Bool) : Ready (Triple.start a b c) a b c :=
  ⟨Drive.loaded Triple.loop _, Triple.ready (Drive.field Triple.loop) a b c⟩

theorem alive (l : Ready x a b c) (n : Nat) :
    Drive.West (frame x n) Triple.loop ∧ Echo.Has (frame x n) (Triple.record a b c) := by
  have w : Echo.West x (Echo.route (Triple.passes 5) (Drive.field Triple.loop)) := by
    rw [←Triple.fixed];exact l.1
  have d := Triple.loaded w l.2
  rw [Triple.fixed (2*n)] at d
  have f := Triple.hold a b c n d.1 d.2
  rw [Echo.compose,Triple.passes,List.length_replicate] at f
  exact f

theorem read (l : Ready x a b c) (n : Nat) :
    Triple.separate (Triple.triple (frame x n))=(a,b,c) := by
  rw [Triple.observe (alive l n).2,Triple.decoded]

theorem age (l : Ready x a b c) (o : r<s) (h : budget (2*(s-r))≤m) :
    word (frame x r) 0 m ≠ word (frame x s) 0 m := by
  have u := alive l r
  have w : Echo.West (frame x r) (Echo.route [Cache.keep] (Drive.field Triple.loop)) := by
    rw [←show Drive.field Triple.loop=Echo.route [Cache.keep] (Drive.field Triple.loop)
      from Triple.fixed 1]
    exact u.1
  have f : station (frame x r) (2*(s-r))=frame x s := by
    rw [frame,frame,Echo.compose,show 5+2*r+2*(s-r)=5+2*s by omega]
  rw [←f]
  apply distinct u.1 (Triple.pass a b c w u.2).1 (by omega) _ h
  rw [f]
  exact (alive l s).1

theorem capped (h : p≤n) : budget p≤budget n := by
  have f := Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (show 52*p≤52*n by omega)
  unfold budget
  omega

theorem recover (l : Ready x a b c) (u : r≤k+n) (v : k≤s) (h : k≤r) (j : s≤k+n)
    (q : word (frame x r) 0 (budget (2*n))=word (frame x s) 0 (budget (2*n))) : r=s := by
  by_cases g : r<s
  · exact (age l g (capped (by omega)) q).elim
  by_cases y : s<r
  · exact (age l y (capped (by omega)) q.symm).elim
  omega

private theorem codes : ∀a b c d e f : Bool,
    Triple.code a b c=Triple.code d e f → (a,b,c)=(d,e,f) := by decide +kernel

def observe (a b c : Bool) (n r : Nat) :=
  word (frame (Triple.start a b c) r) 0 (budget (2*n))

theorem joint (h : k≤r) (u : r≤k+n) (v : k≤s) (j : s≤k+n) :
    observe a b c n r=observe d e f n s ↔ (a,b,c,r)=(d,e,f,s) := by
  constructor
  · intro q
    have g : word (frame (Triple.start a b c) r) 0 50=
        word (frame (Triple.start d e f) s) 0 50 := by
      apply Center.words_equal
      intro i p
      have m : 50≤budget (2*n) := Nat.le_trans (show 50≤budget 0 by decide) (capped (by omega))
      exact inside (i:=i) q (by omega) (by omega)
    rw [show word (frame (Triple.start a b c) r) 0 50=Triple.code a b c
          from (alive (literal a b c) r).2,
        show word (frame (Triple.start d e f) s) 0 50=Triple.code d e f
          from (alive (literal d e f) s).2] at g
    have z := codes _ _ _ _ _ _ g
    simp only [Prod.mk.injEq] at z
    obtain ⟨rfl,rfl,rfl⟩ := z
    rw [recover (literal a b c) u v h j q]
  intro q
  simp only [Prod.mk.injEq] at q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := q
  rfl

theorem deeper (l : Ready x a b c) (k w : Nat) :
    ∃r s,k≤r ∧ r<s ∧ s≤k+2^w ∧
      word (frame x r) 0 w=word (frame x s) 0 w ∧
      word (frame x r) 0 (budget (2*(s-r)))≠word (frame x s) 0 (budget (2*(s-r))) := by
  obtain ⟨r,s,o,u,h⟩ := Cascade.duplicate (2^w) (fun i=>word (frame x (k+i)) 0 w)
    (fun _=>short ..)
  exact ⟨k+r,k+s,by omega,by omega,by omega,h,age l (by omega) (Nat.le_refl _)⟩

end Rule30.Coupler.Archive
