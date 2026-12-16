import Rule30.MarchSwitchRay

namespace Rule30.MovingReel.March.Switch
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (hidden live stored window)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! The arm of the actual instruction ends with the negated
second operand. Overwriting only that cell leaves the remaining
control field and all the data intact. -/

def load (p : Row) := scan (route (orders false) p)
def head (p : Row) (d : Bool) := route (orders d) p
def sense (z : Row) := view (run z 18) 20
def set (z : Row) (d : Bool) : Row := fun j=>if j= -1 then d else z j

theorem sameHead (p : Row) (d : Bool) (j : Int) (l : j< -1) :
    head p d j=head p false j := by
  let r := route (List.replicate 5 keep) p
  have e (i : Nat) : Echo.pair (select d) r i=Echo.pair (select false) r i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Echo.back,Echo.back,ih]
  change Echo.field (select d) r j=Echo.field (select false) r j
  rw [Echo.field,Echo.field]
  split
  · have h : ∀k : Fin 12,(select d).arm.testBit k.val=(select false).arm.testBit k.val := by
      cases d <;> decide +kernel
    exact h ⟨(j+13).toNat,by omega⟩
  rw [e]

theorem high (p : Row) (d : Bool) : head p d (-1)=d := by cases d <;> rfl
theorem low (p : Row) (d : Bool) : head p d (-2)=false := by cases d <;> rfl

theorem decoding (w : Echo.West z (load p)) (h : Has z (stored a b)) :
    sense z (-1)=(!b) ∧ Echo.West (sense z) (head p (!b)) ∧ Has (sense z) (payload a b) := by
  have g : Echo.West z (scan (head p false)) := w
  have r : (∀j< -2,sense z j=head p false j) ∧
      word (sense z) (-2) 14=window a b / 256 := advance g h
  have e : sense z (-1)=(!b) := by
    rw [show (-1:Int)= -2+↑(1:Nat) by decide,←Center.word_bit (n:=14) (k:=1) (sense z) (-2) (by decide),r.2]
    cases a <;> cases b <;> rfl
  refine ⟨e,?_,?_⟩
  · intro j l
    by_cases k : j= -1
    · rw [k,e,high]
    rw [sameHead _ _ _ (by omega)]
    by_cases m : j= -2
    · rw [m,low,show (-2:Int)= -2+↑(0:Nat) by decide,←Center.word_bit (n:=14) (k:=0) (sense z) (-2) (by decide),r.2]
      cases a <;> cases b <;> rfl
    exact r.1 j (by omega)
  have y := r.2
  rw [show 14=2+12 by decide,joined,show (-2:Int)+↑(2:Nat)=0 by decide] at y
  have v := Center.Reverse.short (sense z) (-2) 2
  change word (sense z) 0 12=window a b / 1024
  change word (sense z) (-2) 2<4 at v
  omega

theorem returns (w : Echo.West z (load p)) (h : Has z (stored a b)) :
    Echo.West (station (sense z) 6) p ∧ Has (station (sense z) 6) (live (a && b) (!a && b)) := by
  obtain ⟨_,e,r⟩ := decoding w h
  have g := dispatch a b (!b) e r
  rw [send,Bool.not_not] at g
  exact g

theorem diagnostic (w : Echo.West z (load p)) (h : Has z (stored a b)) (d : Bool) :
    Echo.West (station (set (sense z) d) 6) p ∧
    Has (station (set (sense z) d) 6) (send a d) := by
  obtain ⟨_,e,r⟩ := decoding w h
  apply dispatch a b d
  · intro j l
    change set (sense z) d j=head p d j
    rw [set]
    split
    · subst j;exact (high _ _).symm
    rw [e _ l,sameHead _ _ _ (by omega),sameHead _ d _ (by omega)]
  rw [Has,Center.words_equal (y:=sense z) (b:=0)
    (fun i _=>by rw [set,if_neg (by omega)])]
  exact r

end Rule30.MovingReel.March.Switch
