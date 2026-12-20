import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteResolve

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At the sixth tick all differences between polarities collapse
to a single site. Its entire western suffix is already in
the same state for every possible arrival.
-/

namespace Field.Write.Resolve
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}


def six (c z : Bool) := ((firstTrace c z).take 6).reverse

private theorem firstSix (h : Future x n (firstTrace c z)) :
    trace (steps x 6) n 6=six c z := by
  have p := (Live.split (x:=x) (n:=n) (u:=six c z) (a:=(firstTrace c z).drop 6)
    (by unfold six;rw [List.reverse_reverse,List.take_append_drop];exact h)).1
  rw [At,show (six c z).length=6 by cases c <;> cases z <;> rfl] at p
  exact p

private theorem middle (pol c z : Bool) (r : Fin 17) :
    (Repeat.manyBits (six c z) (key pol)).testBit (2+r.val)=
      (present (test pol c z)).testBit r.val := by
  decide +revert +kernel

theorem window (h : Future x n (firstTrace c z)) (p : drop x n=load pol s) :
    Window (steps x 6) (n+2) 17 (present (test pol c z)).testBit := by
  rw [load] at p
  obtain ⟨w,_⟩ := Stage.unpack p
  intro j l
  rw [Nat.add_assoc]
  change drop (steps x 6) n (2+j)=_
  have e := fillLocalMany (x:=drop x n) (y:=(key pol).testBit) w (six c z) (2+j) (by omega)
  rw [Repeat.before,firstSix h,e,Repeat.many_ok]
  exact middle pol c z ⟨j,l⟩

theorem pin (h : Running x n i c) (p : drop x n=load pol s) :
    steps x 6 (n+2)=bit pol i c := by
  have v := window (headTrace h) p 0 (by decide)
  rw [Nat.add_zero] at v
  rw [v,bit]
  cases test pol c (i==0) <;> rfl

theorem after (hn : 2≤n) (p : drop x n=load pol s) :
    drop (steps x 6) (n+19)=receiver s := by
  rw [load] at p
  obtain ⟨w,t⟩ := Stage.unpack p
  have a : trace (steps x 6) (n+19) 6=prior pol := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at w ⊢
    have e : free 17 (Range.pack (key pol) 17) (prior pol).reverse=true := by
      cases pol <;> decide +kernel
    have g := free_ok (Range.inside (l:=17) w) e
    rw [Future,List.reverse_reverse,List.length_reverse,
      show (prior pol).length=6 by cases pol <;> rfl] at g
    exact g
  rw [Repeat.before,a,t,Repeat.packed]

end Field.Write.Resolve

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
