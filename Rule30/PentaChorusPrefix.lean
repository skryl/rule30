import Rule30.PentaChorusInstall

/-! At command n at most n+1 initial bits have ever reached the
head. This handles unbounded input sizes with one width bound per
command, without padding with live symbols or consulting the answer. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

variable (P : Tape)

theorem initial (u v : Word) (b : Bool) :
    (line (Binary.source P) (u++b::v) u.length).head?=some b := by
  have z := Binary.sweep (P:=P) (w:=u++b::v) (t:=0) (x:=u) (y:=b::v) rfl
  rw [Nat.zero_add] at z
  rw [z]
  rfl

theorem samePrefix {m : Nat} (e : n<m) :
    (line (Binary.source P) (w.take m) n).head?=(line (Binary.source P) w n).head? := by
  by_cases l : w.length≤m
  · rw [List.take_of_length_le l]
  have h : n<w.length := by omega
  have g (x : Word) (d : n<x.length) :
      (line (Binary.source P) x n).head?=some x[n] := by
    have f := initial P (x.take n) (x.drop (n+1)) x[n]
    rw [←List.drop_eq_getElem_cons d,List.take_append_drop,List.length_take,
      Nat.min_eq_left (Nat.le_of_lt d)] at f
    exact f
  rw [g _ (by rw [List.length_take];omega),g _ h,List.getElem_take]

def budget := horizon (Binary.source P) (Binary.source P) n r (n+1)

def installation := device (Binary.source P) (Binary.source P) (w.take (n+1)) n r e (budget n r P)

theorem test :
    Report (installation w n r e P) (budget n r P) (status (Binary.source P) w n e) := by
  apply (common (Binary.source P) (Binary.source P) (w.take (n+1)) n r e
    (List.length_take_le ..) (Nat.le_refl n) (Nat.le_refl r)).of_iff
  cases e
  · simp only [status,if_false,Bool.false_eq_true,samePrefix w n P (Nat.lt_succ_self n)]
  simp only [status,if_true,←List.head?_eq_none_iff,samePrefix w n P (Nat.lt_succ_self n)]

theorem comparison (v : Word) (f : Bool) {t : Nat} (l : t<deadline (budget n r P)) :
    run (installation w n r e P) t 2=run (installation v n r f P) t 2 :=
  (test w n r e P).same (test v n r f P) l

end Rule30.Penta.Chorus
