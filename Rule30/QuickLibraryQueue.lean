import Rule30.QuickLibraryHold
import Rule30.QuickLibraryInvert
import Rule30.QuickLibraryPad

/-!
A hold has four ticks and complements the payload at the selected
bank. The bank selector is preserved. Two holds preserve both bits.
-/
namespace Rule30.Quick.Seven.Library
open Decade (packed Rail)
open FiniteDriver (Machine)

def empty : Wire := Wire.of 0 (fun _ => (false,false))

def times (a : Wire) : Nat → Wire
  | 0 => empty
  | n+1 => a.thenDo (times a n)

def flip : Nat → Bool → Bool
  | 0, v => v
  | n+1,v => flip n (!v)

theorem pair (n : Nat) (v : Bool) : flip (2*n) v=v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,flip,flip,Bool.not_not,ih]

theorem Sends.nil (s : Bank) : Sends empty s s := by
  intro r x h
  exact ⟨fun i l => False.elim (Nat.not_lt_zero i l),x,h,rfl⟩

theorem staying (k : Nat) (m v : Bool) : Sends (times hold k) (slot m v) (slot m (flip k v)) := by
  induction k generalizing v with
  | zero => exact Sends.nil _
  | succ k ih => exact (Hold.proof _ _).trans (ih _)

theorem repeat_inv (k : Nat) (v : Bool) :
    Sends (times invert k) (target v) (target (flip k v)) := by
  induction k generalizing v with
  | zero => exact Sends.nil _
  | succ k ih => exact (Invert.proof _).trans (ih _)

theorem length (a : Wire) (n : Nat) : (times a n).time=a.time*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [times,Wire.thenDo,ih,Nat.mul_succ];omega

def extra (q : Bool) := if q then pad else empty

theorem add_time (q v : Bool) : Sends (extra q) (target v) (target v) := by
  cases q
  · exact Sends.nil _
  · exact Pad.proof _

def setup (a : Wire) (w : Nat) (q : Bool) (e : Nat) :=
  (times hold w).thenDo (a.thenDo ((extra q).thenDo (times invert e)))

theorem wired {a : Wire} {g : Nat} (h : Gate a g) (w : Nat) (q : Bool) (e : Nat) (m v : Bool) :
    Sends (setup a w q e) (slot m v) (target (flip e (pick g m (flip w v)))) :=
  (staying w m v).trans ((h m _).trans ((add_time q _).trans (repeat_inv e _)))

private theorem view : ∀ m v : Bool, ∀ i : Fin (slot m v).count,
    let x := (slot m v).get i.val
    x.testBit 13=m ∧ x.testBit (if m then 16 else 9)=v := by
  decide +kernel

theorem read {x : Nat} {m v : Bool} (h : Fits x (slot m v)) (r : Rail) :
    packed r x 14=m ∧ packed r x (if m then 17 else 10)=v := by
  obtain ⟨i,e⟩ := h
  have b := view m v i
  have l : 20≤(slot m v).width := by cases m <;> cases v <;> decide
  have c : Agree x ((slot m v).get i.val) (slot m v).width := by rw [←e];exact Agree.truncate _ _
  refine ⟨(c 13 (by omega)).trans b.1,?_⟩
  cases m
  · exact (c 9 (by omega)).trans b.2
  · exact (c 16 (by omega)).trans b.2

end Rule30.Quick.Seven.Library
