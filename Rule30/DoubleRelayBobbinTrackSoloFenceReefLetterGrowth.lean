import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterAlarm

/-! The unrestricted signal is not a halting test. One explicit pair of senders produces the signal and then an unbounded phase-two source. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open HiddenTile.Ivy.Fifo (Word)

/-- With two exceptional senders separated by a neutral one, a
genuine signal arrives, although the subsequent source grows. -/
def sample : Bits := fun j => decide (j=0 ∨ j=2)
def demonstration : Word := source 3 sample

def mass : List Bool → Nat
  | [] => 0
  | q::bs => (if q then 2 else 1)+mass bs

def strip (bs : List Bool) := bs.flatMap reply

def more (q : Bool) := if q then [true,false] else [true]

theorem massAppend (xs ys : List Bool) : mass (xs++ys)=mass xs+mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons b xs ih => rw [List.cons_append,mass,mass,ih,Nat.add_assoc]

theorem larger (q : Bool) (bs : List Bool) : mass (bs++more q)=mass (q::bs)+1 := by
  rw [massAppend,mass]
  cases q <;> simp [mass,more] <;> omega

theorem size (xs : List Bool) : mass xs≤(strip xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons b xs ih =>
    change _≤(reply b++strip xs).length
    rw [List.length_append,show (reply b).length=3 by rfl,mass]
    split <;> omega

theorem growOnce {w : Word} {q : Bool} {bs : List Bool} {i : Nat}
    (h : tape w (3*i+2)=strip (q::bs)) :
    tape w (3*(i+1)+2)=strip (bs++more q) := by
  have a := three (a:=true) (b:=q) (c:=false) (v:=strip bs) h
  rw [show 3*(i+1)+2=3*i+2+3 by omega,a]
  unfold strip
  rw [List.flatMap_append]
  simp only [post,Penta.Veil.issue,last,show 3*i+2+1=3*(i+1) by omega,even]
  cases q <;> rfl

theorem witness : tape demonstration 35=strip [false] := by decide +kernel

theorem ever (n : Nat) :
    ∃bs,tape demonstration (3*(11+n)+2)=strip bs ∧ mass bs=n+1 := by
  induction n with
  | zero => exact ⟨[false],witness,rfl⟩
  | succ n ih =>
    obtain ⟨bs,h,w⟩ := ih
    cases bs with
    | nil => simp [mass] at w
    | cons q bs =>
      rw [show 11+(n+1)=11+n+1 by omega]
      exact ⟨_,growOnce h,by rw [larger,w]⟩

theorem grows (n : Nat) : n<(tape demonstration (35+3*n)).length := by
  obtain ⟨bs,h,w⟩ := ever n
  rw [show 35+3*n=3*(11+n)+2 by omega,h]
  have := size bs
  omega

theorem never : ¬halts demonstration := by
  rintro ⟨t,h⟩
  have m : tape demonstration (35+3*t)≠[] := by
    intro z
    have a := grows t
    rw [z,List.length_nil] at a
    omega
  exact Penta.Veil.earlier_live _ _ _ m t (by omega) h

theorem positive :
    let y := board 2 3 (direct sample)
    Door.heard y 0 244 ∧ First y 245 ∧ ¬halts demonstration := by
  have a := first (p:=direct sample) (g:=2) (n:=3) (i:=0)
    (by decide) (by decide) (fun _ h => by omega) rfl
  exact ⟨a.2.1,a.2.2,never⟩

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
