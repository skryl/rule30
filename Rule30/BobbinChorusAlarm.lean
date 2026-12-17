import Rule30.BobbinChorusSignal

/-! All earlier windows and all future phases miss every alarm on the intact installation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def phase (d : Nat) : Fin 13 := ⟨(d-11)%13,by omega⟩
def mark (n d : Nat) := due n+(d-11)

theorem after (n u : Nat) (c : Fin 13) (h : u%13=c.val) (j : Fin 8) :
    actual n (due n+u) (-11+↑j.val) = normal c j := by
  have z := ((Reach.locked (Crossing.silent (n:=n)) u).1.phase
    (u:=4+c.val) (by omega)) (11-j.val)
  rw [←run_add] at z
  rw [actual,Echo.start,Crossing.row,Copper.translate,
    show Crossing.base n+(-11+↑j.val)=Crossing.base n-↑(11-j.val:Nat) by omega]
  exact z

theorem quiet (c : Fin 13) (n t : Nat) : ¬(detector c).fires (actual n t) := by
  rw [fires]
  intro h
  by_cases e : t<due n
  · by_cases u : t+48<due n
    · apply nonzero c
      intro j
      rw [←h]
      exact (Crossing.stillBlank n true true t _ (by omega)).symm
    exact noEarly ⟨due n-t,by omega⟩ (by dsimp;omega) c
      (fun j => (preamble n (s:=due n-t) (t:=t) (by omega) (by omega) j.val).symm.trans (h j))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  let a : Fin 13 := ⟨u%13,by omega⟩
  exact noLate a c (fun j => (after n u a rfl j).symm.trans (h j))

theorem exactHit (g : 11≤d) (h : Rightmost x (actual n (mark n d)) (site n (mark n d) d)) :
    (detector (phase d)).fires x := by
  rw [show site n (mark n d) d= -11 by rw [Echo.coordinates];unfold mark;omega] at h
  rw [fires]
  intro j
  have f := after n (d-11) (phase d) rfl j
  by_cases l : j.val=0
  · rw [signal,decide_eq_true l,Bool.xor_true,←f,l,Int.natCast_zero,Int.add_zero]
    exact Bool.eq_not_of_ne h.1
  rw [signal,decide_eq_false l,Bool.xor_false,h.2 _ (by omega)]
  exact f

theorem tooEarly (c : Fin 13) (l : t<mark n d) (g : 11≤d)
    (h : Rightmost x (actual n t) (site n t d)) :
    ¬(detector c).fires x := by
  intro f
  apply quiet c n t
  rw [fires] at f ⊢
  intro j
  rw [←h.2 _ (by rw [Echo.coordinates];unfold mark at l;omega)]
  exact f j

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
