import Rule30.WatchHeadSirenAperture

/-! Both low phases use the same ordinary input cell. The other
five cells determine whether it is enabled, without measuring a
clock. The same test covers every pulse and every starting word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Watched (alarm)
open Watched.Control (Gap act jump gate First)
def permit (long : Bool) (a b c d e : Bool) :=
  !a && (b || c) && !(long && b && c && (d || e))

def length (long : Bool) : Nat := if long then 6 else 4

abbrev base (long : Bool) (v : Nat) :=
  if long then waiting v else receiver v

def pass (long : Bool) (v : Nat) := if long then act 5 v else act 3 v

def enable (x : Row) :=
  x 0=false ∧ x 1=false ∧ permit (x (-4)) (x 3) (x 4) (x 5) (x 6) (x 7)=true

def put (v : Nat) := permit true (v.testBit 2) (v.testBit 3) (v.testBit 4)
  (v.testBit 5) (v.testBit 6)

theorem slow (v : Nat) (h : v.testBit 0=false) :
    (act 5 v).testBit 0=(!v.testBit 1 && put v) := by
  have b := Watched.initial v 7
  have w : ∀ i : Fin 128, i.val.testBit 0=false →
      (act 5 i.val).testBit 0=(!i.val.testBit 1 && put i.val) := by decide +kernel
  rw [Watched.Control.act_match (n:=1) 5 b 0 (by decide)]
  have a := w ⟨v%128,by omega⟩ ((b 0 (by decide)).symm.trans h)
  dsimp only [put] at a ⊢
  rw [b 1 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide),
    b 5 (by decide),b 6 (by decide)]
  exact a

theorem fast (v : Nat) (h : v.testBit 0=false) :
    (act 3 v).testBit 0=(!v.testBit 1 && permit false (v.testBit 2)
      (v.testBit 3) (v.testBit 4) (v.testBit 5) (v.testBit 6)) := by
  have b := Watched.initial v 7
  have c := Watched.Control.act_match (n:=3) 3 b
  have w : ∀ i : Fin 128, i.val.testBit 0=false →
      (act 3 i.val).testBit 0=(!i.val.testBit 1 && permit false (i.val.testBit 2)
        (i.val.testBit 3) (i.val.testBit 4) (i.val.testBit 5)
        (i.val.testBit 6)) := by decide +kernel
  rw [c 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide),
    b 5 (by decide),b 6 (by decide)]
  exact w ⟨v%128,by omega⟩ ((b 0 (by decide)).symm.trans h)

theorem mark (l : Bool) (v : Nat) : base l v 0=false ∧ base l v (-4)=l := by
  cases l <;> exact ⟨rfl,rfl⟩

theorem data (l : Bool) (v i : Nat) : base l v (↑i+1)=v.testBit i := by
  rw [Int.add_comm]
  cases l <;> exact Watched.Control.right ..

theorem scan (l : Bool) (v : Nat) (h : v.testBit 0=false) :
    (pass l v).testBit 0=true ↔ enable (base l v) ∧ base l v 2=false := by
  have a (i : Nat) := data l v i
  change _ ↔ (base l v 0=false ∧ base l v (↑(0:Nat)+1)=false ∧
    permit (base l v (-4)) (base l v (↑(2:Nat)+1)) (base l v (↑(3:Nat)+1))
      (base l v (↑(4:Nat)+1)) (base l v (↑(5:Nat)+1)) (base l v (↑(6:Nat)+1))=true) ∧
      base l v (↑(1:Nat)+1)=false
  simp only [(mark l v).1,(mark l v).2,a,h]
  cases l <;> simp [pass,fast v h,slow v h,put,and_comm]

theorem transfer (l : Bool) (v : Nat) (h : v.testBit 0=false) :
    Gap (base l v) (length l) (base (!l) (pass l v)) := by
  cases l
  · exact jump [3] v h
  exact jump [] v h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
