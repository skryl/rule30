import Rule30.DoubleRelayBobbinTrackQuietClash
import Rule30.DoubleRelayBobbinTrackQuietCycles

/-! At a predetermined later tick, the four sites beginning on the
authenticated moving ray read one of the two westbound entry words
iff the original bit was high. The entry preserves its meaning through
arbitrary western modifications. Actual westbound motion additionally
requires the Steer medium at the entry epoch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Clash
open HiddenTile.Ivy.Fifo (Word line)
open Quick.Seven.Library
open TrackBeacon (clock pair)
open Packet (Has)
set_option Elab.async false

def gap (k : Nat) := (-1-clock.tap (k+1)).toNat
def delay (k : Nat) := wait (gap k)
def code (k : Nat) (b : Bool) := entrance (gap k)+(!b).toNat
def Entry (x : Row) (a : Int) := Has x a 4 4 ∨ Has x a 4 8

theorem dist {k : Nat} (h : 3≤k) :
    6≤gap k ∧ clock.tap (k+1)= -1-↑(gap k) := by
  have := margin k
  unfold gap
  omega

theorem marker {x : Row} {a : Int} {k : Nat} {b : Bool} (g : Has x a 4 (code k b)) :
    Entry x a ↔ b=true := by
  cases b
  · have e : x a=true := by
      have f := g 0 (by decide)
      rw [Int.natCast_zero,Int.add_zero,code] at f
      rw [←f]
      rcases codes (gap k) with h|h <;> rw [h] <;> decide
    constructor
    · rintro (v|v) <;> have z := v 0 (by decide) <;>
        rw [Int.natCast_zero,Int.add_zero,e] at z <;> contradiction
    simp
  rw [code,Bool.not_true,Bool.toNat_false,Nat.add_zero] at g
  refine iff_of_true ?_ rfl
  rcases codes (gap k) with e|e <;> rw [e] at g
  · exact .inl g
  exact .inr g

theorem ready {x : Row} {k : Nat} (size : 3≤k)
    (h : ∀i>clock.tap (k+1),x i=pair i) :
    Has (run x (delay k)) (clock.tap (k+1)+↑(delay k)) 4 (code k (x (clock.tap (k+1)))) := by
  have f := dist size
  have e (j : Nat) (l : j<4) : run pair (delay k) (clock.tap (k+1)+↑(delay k)+↑j)=
      (entrance (gap k)+1).testBit j := by
    rw [f.2]
    exact clean _ f.1 j l
  intro j l
  cases u : x (clock.tap (k+1))
  · have p : run x (delay k) (clock.tap (k+1)+↑(delay k)+↑j)=
        run pair (delay k) (clock.tap (k+1)+↑(delay k)+↑j) := by
      apply light_cone
      intro i b _
      by_cases g : i=clock.tap (k+1)
      · rw [g,u]
        exact (reference k).symm
      exact h _ (by omega)
    rw [p,e j l]
    rfl
  have a : Rightmost x pair (clock.tap (k+1)) := by
    refine ⟨?_,h⟩
    rw [u,show pair (clock.tap (k+1))=false from reference _]
    decide
  have g := a.after (delay k)
  by_cases hj : j=0
  · subst j
    have z := e 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at z
    rw [Int.natCast_zero,Int.add_zero,code]
    have m := g.1
    rw [z] at m
    rcases codes (gap k) with q|q <;> rw [q] at m ⊢ <;>
      exact (show ∀u : Bool,u≠true → false=u by decide) _ m
  rw [g.2 _ (by omega),e j l,code]
  have v : ∀j : Fin 4,0<j.val → (4:Nat).testBit j.val=(5:Nat).testBit j.val ∧
      (8:Nat).testBit j.val=(9:Nat).testBit j.val := by decide
  have w := v ⟨j,l⟩ (by simp;omega)
  rcases codes (gap k) with q|q <;> rw [q]
  · exact w.1
  exact w.2

theorem encounter {w : Word} {s k : Nat} (size : 3≤k)
    (a : 2^(k+1)∣age 0 w+s) :
    Has (run (board w) (s+delay k)) (position k (s+delay k)) 4 (code k (ray (board w) k s)) := by
  have d := ready (x:=Ruler.frame (board w) s) size (east a)
  intro i l
  have e := d i l
  change (code k (Ruler.frame (board w) s (clock.tap (k+1)))).testBit i=_
  rw [show clock.tap (k+1)+↑(delay k)+↑i=clock.tap (k+1)+↑i+↑(delay k) by omega] at e
  change _=Ruler.frame (Ruler.frame (board w) s) (delay k) (clock.tap (k+1)+↑i) at e
  rw [←Ruler.add] at e
  rw [position,Int.add_right_comm]
  exact e

theorem retry (p : CTS.Program) (w : Word) (r : Nat → Nat) {k : Nat} (size : 3≤k) (u : Nat) :
    let s := late k (tick p w.length (board w) r k) u
    Has (run (board w) (s+delay k)) (position k (s+delay k)) 4
      (code k ((line p w k).headD false)) := by
  have g : 2^(k+1)∣age 0 w+late k (tick p w.length (board w) r k) u := by
    rw [late,←Nat.add_assoc]
    exact Nat.dvd_add (opening p w r k)
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
  have h := encounter size g
  rw [periodic] at h
  rw [←retry_bits p w r k]
  exact h

theorem west {x : Row} {a : Int} (e : Entry x a) (wall : ∀i<a,x i=Steer.wall a i)
    (m : Nat) :
    Steer.Present (run x (65+65*m)) (a-19-19*↑m) false := by
  have h : Steer.Present (run x 65) (a-19) false := by
    rcases e with g|g
    · exact Steer.west_entry wall g
    exact (show Steer.Present x a false from ⟨wall,g⟩).next
  rw [run_add,show a-19-19*↑m=a-19+(-19)*↑m by omega]
  exact h.repeat m

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Clash
