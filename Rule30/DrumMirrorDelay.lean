import Rule30.DrumMirrorRegister

/-! Triple spacing with arbitrarily late delivery. The initial strip
depends on the number of delays and is independent of all three writes. -/
namespace Rule30.DrumMirror.Rail
open EdgeTrain (put)
open Recurrent (frame frame_add translate)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def program (n : Nat) := entry++(copies hold (3*n)++leave)
def board (n : Nat) (tail : Row) := prepare (program n) 203 seed tail

theorem cells (n : Nat) : (program n).length=48+24*n := by
  have d (k : Nat) : (copies hold k).length=8*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [copies,List.length_append,ih,show hold.length=8 by rfl];omega
  rw [program,List.length_append,List.length_append,d,show entry.length=25 by rfl,
    show leave.length=23 by rfl]
  omega

theorem launch {x : Row} {qs : List Nat} (h : Held x (entry++qs) 203 seed) (w : Fin 8) :
    Held (frame (go x (ports w)) 18) qs 28 (memory w) := by
  have g := h.go safe_entry (by decide) (send w) (by rfl)
  rw [send,go_append,go_none] at g
  exact ⟨g.tape,g.data.replace (by decide) (stores w)⟩

theorem distinct : ∀ u v : Fin 8,
    Packet.agree 28 (memory u) (memory v)=true → u=v := by decide +kernel

theorem splitCopies (qs : List Nat) (k d : Nat) :
    copies qs (k+d)=copies qs k++copies qs d := by
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih =>
    rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem checkpoint (n k : Nat) (within : k≤3*n) (tail : Row) (w : Fin 8) :
    Packet.Has (frame (go (board n tail) (ports w)) (18+8*k)) 0 28 (memory w) := by
  have h : Held (board n tail) (entry++(copies hold (3*n)++leave)) 203 seed :=
    prepared _ _ _ _
  have u := launch h w
  rw [show 3*n=k+(3*n-k) by omega,splitCopies,List.append_assoc] at u
  have g := (u.loop safe_hold (keeps w)).data
  rw [← frame_add,show hold.length=8 by rfl] at g
  exact g

theorem retained (n : Nat) (tail : Row) (w : Fin 8) :
    Held (frame (go (board n tail) (ports w)) (18+24*n)) leave 28 (memory w) := by
  have h : Held (board n tail) (entry++(copies hold (3*n)++leave)) 203 seed :=
    prepared _ _ _ _
  have g := (launch h w).loop safe_hold (keeps w)
  rw [← frame_add,show 18+hold.length*(3*n)=18+24*n by rw [show hold.length=8 by rfl];omega] at g
  exact g

theorem reading {x : Row} {w : Fin 8} (h : Held x leave 28 (memory w)) (i : Fin 3) :
    frame x (turn i) 6=w.val.testBit i.val := by
  let seg := leave.take (turn i)
  have k : seg++leave.drop (turn i)=leave := List.take_append_drop _ _
  have ok : seg.all safe=true := by
    have u := safe_leave
    rw [← k,List.all_append,Bool.and_eq_true] at u
    exact u.1
  have l : seg.length=turn i := by
    rw [show seg=leave.take (turn i) by rfl,List.length_take,
      Nat.min_eq_left (by rw [show leave.length=23 by rfl];unfold turn;omega)]
  rw [← k] at h
  have z := h.see ok (releases w i).1
  rw [l] at z
  exact z.trans (releases w i).2

theorem delivery (n : Nat) (tail : Row) (w : Fin 8) (i : Fin 3) :
    frame (go (board n tail) (ports w)) (23+24*n+9*i.val) 6=w.val.testBit i.val := by
  have e := reading (retained n tail w) i
  rw [← frame_add,show 18+24*n+turn i=23+24*n+9*i.val by unfold turn;omega] at e
  exact e

end Rule30.DrumMirror.Rail
