import Rule30.DoubleRelayBobbinTrackMirrorShadow

/-! Every translated positive command in the quiet orbit is spurious. None is a genuine opening at any ordinal, including all commands before the terminal cycle. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Contact (Open)

private theorem indexed (p : CTS.Program) {a b : Nat} {w v : Word}
    (e : Queue.install p (3*a) w=Queue.install p (3*b) v) : a=b ∧ w=v := by
  let q := Queue.panel p
  have u : q.touch (Queue.install p (3*a) w) (3*a) := q.touched ..
  rw [e] at u
  have l : 3*a=3*b := q.unique u (q.touched ..)
  have r : a=b := by omega
  subst b
  refine ⟨rfl,?_⟩
  have g := (Retry.exact_word q (3*a) w w).mpr rfl
  change Retry.inspect (Queue.install p (3*a) w) _=true at g
  rw [e] at g
  exact ((Retry.exact_word q (3*a) w v).mp g).symm

/-- Opening rank and complete queue state agree at any identical pair
of authenticated moving rows, even on two independent installations. -/
theorem identified {p : CTS.Program} {u v : Word} {n m t s : Nat}
    (o : Open p.size (Queue.data p).length ((Queue.code p).row u) n t)
    (r : Open p.size (Queue.data p).length ((Queue.code p).row v) m s)
    (g : Ruler.frame ((Queue.code p).row u) t=Ruler.frame ((Queue.code p).row v) s) :
    n=m ∧ iterateSource CTS.next (CTS.initial p u) n=iterateSource CTS.next (CTS.initial p v) m := by
  rw [o.arrival,r.arrival] at g
  obtain ⟨rfl,f⟩ := indexed p g
  refine ⟨rfl,?_⟩
  have d := o.full.1.trans r.full.1.symm
  generalize iterateSource CTS.next (CTS.initial p u) n=x at f d ⊢
  generalize iterateSource CTS.next (CTS.initial p v) n=y at f d ⊢
  cases x;cases y;rw [CTS.Config.mk.injEq];exact ⟨d,f⟩

local notation "P" => Latch.Script.program
local notation "L" => List.length (Queue.data P)

def opening (x y : Nat) := Open (P).size L (board x y)

/-- Across opposite answers no two authenticated launch rows match at
any dates or ordinals, even before the counter test reaches a zero. -/
theorem disjoint {a b n m t s : Nat} (l : a<b)
    (o : opening a b n t) (r : opening b a m s) :
    Ruler.frame (board a b) t≠Ruler.frame (board b a) s := by
  intro g
  obtain ⟨rfl,h⟩ := identified (p:=P) (u:=tape a b) (v:=tape b a) o r g
  have u := Latch.Script.correct program (start a b)
  have v := Latch.Script.correct program (start b a)
  obtain ⟨j,q⟩ := u.stable ((decides a b).mpr (Nat.le_of_lt l))
  have d : iterateSource CTS.next (CTS.initial P (tape a b)) (j+40*n)=
      Latch.seed Latch.Script.P := (q n).1
  rw [show j+40*n=n+(j+39*n) by omega,Code.plus,h,←Code.plus] at d
  exact Nat.not_le_of_gt l ((decides b a).mp
    (v.explicit.mp ⟨_,Latch.sample _ d⟩))

theorem Twin.missing {k M a b D : Nat} (e : Twin k M a b D) {n t : Nat}
    (o : opening a b n t) (m : Nat) :
    ¬opening b a m (D+t) := fun r => disjoint e.ordered o r (e.same t).2.symm

end Rule30.DoubleRelay.Bobbin.Track.Mirror
