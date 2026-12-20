import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At tick eight the entire difference between the two records
is one site. All inputs on the east and all subsequent raw
material on the west stay identical in the two orbits.
-/

namespace Field.Write
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def stem (c z : Bool) := ((firstTrace c z).take 8).reverse
def eight := (digits "20021220").reverse

private theorem inlet (h : Running x n i c) :
    trace (steps x 8) n 8=stem c (i==0) := by
  let f := firstTrace c (i==0)
  have l : (f.take 8).reverse.length=8 := by
    unfold f
    cases c <;> cases (i==0) <;> rfl
  have g := Live.split (x:=x) (n:=n) (u:=(f.take 8).reverse) (a:=f.drop 8)
    (by rw [List.reverse_reverse,List.take_append_drop];exact headTrace h)
  have p := g.1
  rw [At,l] at p
  exact p

private theorem part (h : Running x n i c) (p : drop x n=load d s) (l : j<34) :
    steps x 8 (n+j)=(Repeat.manyBits (stem c (i==0)) (code d)).testBit j := by
  have m : ∀j<34,drop x n j=(code d).testBit j := fun _ l => (congrFun p _).trans (if_pos l)
  change drop (steps x 8) n j=_
  rw [Repeat.before,inlet h,fillLocalMany m _ _ l,Repeat.many_ok]

theorem pin (h : Running x n i c) (p : drop x n=load d s) : steps x 8 (n+17)=(!d) := by
  rw [part h p (by decide)]
  cases c <;> cases d <;> cases (i==0) <;> decide +kernel

theorem out (hn : 2≤n) (p : drop x n=load d s) :
    drop (steps x 8) (n+34)=fillTrace eight s := by
  rw [load] at p
  obtain ⟨w,t⟩ := Stage.unpack p
  have a : trace (steps x 8) (n+34) 8=eight := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at w ⊢
    have e : free 32 (Range.pack (code d) 32) eight.reverse=true := by
      cases d <;> decide +kernel
    exact free_ok (Range.inside (l:=32) w) e
  rw [Repeat.before,a,t]

private theorem bits (u v c z : Bool) :
    Repeat.manyBits (stem c z) (code u) ^^^ Repeat.manyBits (stem c z) (code v)=
      if u==v then 0 else 2^17 := by
  decide +revert +kernel

theorem pair (hn : 2≤n) (h : Running x n i c) (a : ∀j<n,x j=y j)
    (p : drop x n=load d s) (r : drop y n=load b s) :
    steps y 8=RingScan.replace (steps x 8) (n+17) (!b) := by
  have g := Machine.Fixed.localState hn h a
  funext k
  by_cases l : k<n
  · rw [RingScan.replace,if_neg (by omega),Machine.Fixed.tickSame a 8 k l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤k)
  by_cases t : j=17
  · rw [t,RingScan.replace,if_pos rfl,pin g r]
  rw [RingScan.replace,if_neg (by omega)]
  by_cases m : j<34
  · have v : (steps x 8 (n+j) ^^ steps y 8 (n+j))=false := by
      rw [part h p m,part g r m,←Nat.testBit_xor,bits]
      split
      · simp
      rw [Nat.testBit_two_pow]
      simp [t,Ne.symm t]
    exact (by decide : ∀u v : Bool,(u ^^ v)=false → v=u) _ _ v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34≤j)
  rw [←Nat.add_assoc]
  exact congrFun ((out hn r).trans (out hn p).symm) k

end Field.Write

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
