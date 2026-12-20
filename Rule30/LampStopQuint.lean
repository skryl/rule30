import Rule30.LampStopQuintCode
import Rule30.LampStopBorrowToggleVerify

/-!
A moving interface of fourteen sites. One card lasts ten ordinary
ticks. Its east endpoint shifts four sites west. The right half-line
is free at every step.
-/
namespace Rule30.LampStop.Quint
open HiddenTile
open Restart (under ladder rewind)
open Ruler (frame)
open Borrow.Toggle (canonical Word)

def Fits (x : Row) (j : Int) (y : Row) := ∀i,i≤j → x i=y i

def Good (w : Word) := ∀(x : Row) (j : Int), Strip x (j-13) 14 w.bits →
  ∀t,t<10 → ∃q : Fin 4,Strip (frame x t) (j-13) 2 q.val ∧ canonical q.val=w.clock t

def plant (j : Int) (w : Word) (y : Row) : Row := fun i =>
  if i<j-13 then under w.clock (j-3) 10 y i
  else if i≤j then w.bits.testBit (i-(j-13)).toNat else false

variable {w : Word} {x y : Row} {j : Int}

theorem sites (h : Fits x j (plant j w y)) : Strip x (j-13) 14 w.bits := by
  intro i l
  rw [h _ (by omega),plant,if_neg (by omega),if_pos (by omega),
    show (j-13+↑i-(j-13)).toNat=i by omega]

private theorem effective (q : Fin 4) (z : Nat → Bool) (i : Nat) :
    ladder q.val z (i+1)=ladder (canonical q.val) z (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4, ∀b : Bool,
      Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      Station.prepend ((canonical q.val).testBit 0,(canonical q.val).testBit 1) b) q (z 0)
  | succ i ih => rw [ladder,ih];rfl

theorem step (h : Fits x j (plant j w y)) (v : Good w) :
    Fits (run x 10) (j-4) y := by
  let z := fun r : Nat => y (j-3-↑r-1)
  have trace (r u : Nat) (e : r+u=10) :
      ∀i : Nat, frame x r (j-13-↑i-1)=rewind w.clock r u z i := by
    induction r generalizing u with
    | zero =>
      intro i
      rw [Ruler.origin,h _ (by omega),plant,if_pos (by omega),under,show u=10 by omega,
        show (j-3-↑(10:Nat)-(j-13-↑i-1)-1:Int).toNat=i by omega]
    | succ r ih =>
      obtain ⟨q,b,c⟩ := v x j (sites h) r (by omega)
      apply Restart.recover b (y:=rewind w.clock (r+1) u z)
      intro i
      rw [effective,c,ih (u+1) (by omega)]
      rfl
  intro i hi
  have a := trace 10 0 rfl (j-4-i).toNat
  rw [frame,show j-13-↑(j-4-i).toNat-1+↑(10:Nat)=i by omega,rewind] at a
  dsimp only [z] at a
  rwa [show j-3-↑(j-4-i).toNat-1=i by omega] at a

namespace Verify
open Borrow.Toggle.Verify (test mem options next)
variable {t k p d : Nat} {s : List Nat}

def verify (w : Word) :=
  decide (w.bits<2^14) && test w 15 0 [w.bits,2^14+w.bits] 10

theorem successor (h : Strip (frame x t) (j-13) k p) (l : p∈s) :
    ∃q∈next k s, Strip (frame x (t+1)) (j-13) (k-1) q := by
  rcases h.branch with a|a
  · exact ⟨_,mem (List.mem_flatMap.mpr ⟨_,l,by simp [options]⟩),
      a.next.trim (m:=k-1) (q:=tick (p%2^k)%2^(k-1)) (by omega) rfl⟩
  exact ⟨_,mem (List.mem_flatMap.mpr ⟨_,l,by simp [options]⟩),
    a.next.trim (m:=k-1) (q:=tick (2^k+p%2^k)%2^(k-1)) (by omega) rfl⟩

theorem sound (h : Strip (frame x t) (j-13) k p) (l : p∈s)
    (g : d<k) (ok : test w k t s d=true) (u : Nat) (a : t≤u) (b : u<t+d) :
    ∃q : Fin 4,Strip (frame x u) (j-13) 2 q.val ∧ canonical q.val=w.clock u := by
  induction d generalizing p s k t with
  | zero => omega
  | succ d ih =>
    rw [test,Bool.and_eq_true] at ok
    by_cases e : t=u
    · subst u
      refine ⟨⟨p%4,Nat.mod_lt _ (by decide)⟩,h.trim (by omega) rfl,?_⟩
      exact beq_iff_eq.mp (List.all_eq_true.mp ok.1 p l)
    obtain ⟨q,m,z⟩ := successor h l
    exact ih z m (by omega) ok.2 (by omega) (by omega)

theorem valid (h : verify w=true) : Good w := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x j s u v
  rcases s.branch with b|b <;> rw [Nat.mod_eq_of_lt h.1] at b
  · have a : Strip (frame x 0) (j-13) 15 w.bits := by rw [Ruler.origin];exact b
    exact sound a (by simp) (by decide) h.2 u (by omega) (by omega)
  have a : Strip (frame x 0) (j-13) 15 (2^14+w.bits) := by rw [Ruler.origin];exact b
  exact sound a (by simp) (by decide) h.2 u (by omega) (by omega)

end Verify
end Rule30.LampStop.Quint
