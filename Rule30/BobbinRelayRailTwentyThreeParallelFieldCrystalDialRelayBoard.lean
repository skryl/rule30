import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayLine

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One finite board emits all result bits in little-endian order. No
intervening reads enter the evolution. The numerical decoder below only
adds up the raw answer bits after the fact.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.Trio.Logic

def tape (c : Bool) (u : Items) := Machine.Fixed.supply 0 c (stock 0 u empty)
def size (m : Nat) := 16+lengthAt 0 m
def trim (c : Bool) (u : Items) := Rec.concat (tape c u) (size u.length) empty
def board (c : Bool) (u : Items) := RingScan.row (trim c u)

def read (y : Row) (i r : Nat) : Bool :=
  let t := elapsed 0 i+10
  Rule30.run y t (↑t-↑(size i+r))

theorem finite (c : Bool) (u : Items) (z : Int) (l : z≤ -↑(size u.length) ∨ 0<z) :
    board c u z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [trim,Rec.concat,if_neg (by omega)];rfl

theorem within (p i l' : Nat) (l : i<span (age 0 p)) (e' : p<l') : size p+i<size l' := by
    suffices ∀ k j m, i<span (age j k) → lengthAt j k+i<lengthAt j (k+1+m) by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le e'
      exact Nat.add_assoc _ _ _ ▸ Nat.add_lt_add_left (this _ _ _ l) _
    intro k j m h
    unfold lengthAt
    induction k generalizing j with
    | zero =>
      rw [schedule,Nat.zero_add,Nat.add_comm 1 m,schedule]
      simp only [age] at h
      omega
    | succ k ih =>
      rw [Nat.succ_add,schedule,schedule]
      have := ih (next j) h
      omega

theorem physical (p q : Items) (a b c : Bool) :
    let y := board c (p++(a,b)::q)
    read y p.length 6=sum a b (delivered c p) ∧
    read y p.length 8=carryBit a b (delivered c p) := by
  let d := p++(a,b)::q
  have same : ∀j<size d.length,trim c d j=tape c d j :=
    fun _ l => if_pos l
  have g (r : Nat) (l : r≤8) :
      read (board c d) p.length r=steps (tape c d) (elapsed 0 p.length+10) (size p.length+r) := by
    have h : size p.length+r<size d.length := by
      exact within _ _ _ (by unfold span;omega) (by simp [d])
    refine Eq.trans ?_ (Machine.Fixed.tickSame same _ _ h)
    simpa only [read,board,RingScan.atTime,Cascade.frame,Int.zero_add] using
      congrFun (run_eq (trim c d) (elapsed 0 p.length+10)) (size p.length+r)
  obtain ⟨m,f⟩ := Machine.Fixed.start 0 c (stock 0 d empty)
  obtain ⟨h₁,h₂⟩ := digit p q a b m.mark f
  exact ⟨(g 6 (by decide)).trans h₁,(g 8 (by decide)).trans h₂⟩

theorem localWiring (p q p' q' : Items) (a b c c' : Bool)
    (e : p.length=p'.length) (l : i<span (age 0 p.length)) :
    trim c (p++(a,b)::q) (size p.length+i)=
      trim c' (p'++(a,b)::q') (size p.length+i) := by
  have bound := within p.length i
  rw [trim,trim,Rec.concat,Rec.concat,if_pos (bound _ l (by simp)),
    if_pos (bound _ l (by simp only [List.length_append,List.length_cons];omega)),size,Nat.add_assoc]
  change Rec.concat _ 16 _ _=Rec.concat _ 16 _ _
  rw [Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  exact isolated p q p' q' a b 0 empty empty e l

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
