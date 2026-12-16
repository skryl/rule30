import Rule30.BobbinLacePortHead

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! A literal low register sample at every genuine command in
the first three complete turns and all the way to exhaustion for
the cases that terminate. -/
variable (u : Pairs) (z : Nat)

def shows (u : Pairs) (z t l : Nat) :=
  ∀ i<l, front u (t+i) (q u z (t+i))

theorem portion (x y w : Word) (t : Nat) (e : line source (start u) t=w)
    (d : x.length=t) (h : stream u++printed (code u)++zeros u=x++(w++y)) :
    shows u z t w.length := by
  intro i g
  have a := offset _ _ [] _ i (e.trans (List.append_nil _).symm) g
  have v := seen u z (t+i) w[i] (by
    rw [h,List.getElem?_append_right (by omega),d,Nat.add_sub_cancel_left,
      List.getElem?_append_left g,List.getElem?_eq_getElem g])
  rw [front,v]
  obtain ⟨c,b⟩ := a
  rw [List.getElem?_eq_getElem g] at b
  cases p : line _ _ _ with
  | nil => exact (c p).elim
  | cons m l =>
    rw [p] at b
    exact ⟨l,congrArg (· :: l) b⟩

theorem firstTurn : shows u z 0 (start u).length := by
  apply portion u z [] (children (letters (code u))++printed (code u)++zeros u)
    (start u) 0 rfl rfl
  simp [stream,List.append_assoc]

theorem secondTurn :
    shows u z (start u).length (children (letters (code u))).length := by
  have e := produced (start u) 0
  change line source (start u) (0+(start u).length)=children (scan 0 (load (code u))).ones at e
  rw [input,Nat.zero_add] at e
  apply portion u z (start u) (printed (code u)++zeros u) _ _ e rfl
  simp [stream,List.append_assoc]

theorem newTurn : shows u z (secondEnd u) (printed (code u)).length := by
  apply portion u z (stream u) (zeros u) _ _ (written u) (leadLength u)
  rw [List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
