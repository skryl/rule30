import Rule30.SuccinctWestPairCode

/-! The whole eastern half returns after 16 blocks. The arbitrary
western continuation need never repeat. -/
namespace Rule30.Succinct.West.Wave.Pair
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local irreducible] Rule30.run

def View (x : Row) (o : Int) (a : Nat) : Prop :=
  (∀i : Nat,i<11 → x (o+↑i)=a.testBit i) ∧
  (∀i : Nat,x (o+11+↑i)=supply ↑i)

variable {x : Row} {o : Int} {a : Nat} {u v : Bool}

theorem covers (h : View x o a) (i : Nat) (l : i<1083) :
    (pulse a).testBit i=x (o+↑i) := by
  by_cases b : i<11
  · have t := join_left (L:=1) (j:=0) (x:=a) (y:=Dock.sheet 5 >>> 23) (by decide) b
    simpa only [bit,Nat.one_mul,Nat.add_zero,pulse,h.1 i b] using t
  have t := join_right (L:=1) (j:=0) (x:=a) (y:=Dock.sheet 5 >>> 23) (n:=11) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at t
  rw [pulse,t,Nat.testBit_shiftRight,Dock.sheetBit _ _ (by omega),show o+↑i=o+11+↑(i-11:Nat) by omega,h.2]
  unfold Packet.supply supply pattern
  rw [show (3:Int)+↑(23+(i-11):Nat)=26+↑(i-11:Nat) by omega]

theorem probe (h : View x o a) (t i : Nat) (e : i+2*t<1083) :
    run x t (o+↑t+↑i)=(evolve (pulse a) t).testBit i := by
  rw [clock x o _ _ (covers h) t i e]
  congr 1
  omega

theorem pass (h : View x o a) (i : Nat) :
    run x 536 (o+536+11+↑i)=supply ↑i := by
  let s : Int := 26-(o+11)
  have eq (j : Int) (a : o+11≤j) : x j=pattern 4 s j := by
    have w := h.2 (j-(o+11)).toNat
    rw [show o+11+↑(j-(o+11)).toNat=j by omega] at w
    rw [w,supply,pattern,pattern,show 26+↑(j-(o+11)).toNat=s+j by unfold s;omega]
  have e : run x 536 (o+536+11+↑i)=run (pattern 4 s) 536 (o+536+11+↑i) :=
    light_cone fun j l _ => eq j (by omega)
  have p := Packet.drift s 67
  rw [e,p,supply,pattern,pattern]
  change Barrier.blue.testBit (((s+67+(o+536+11+↑i))%67).toNat) =
    Barrier.blue.testBit ((((26:Int)+↑i)%67).toNat)
  congr 2
  unfold s
  omega

theorem rotate {j : Nat} (h : View x o (code u v j)) (l : j<16) :
    View (run x 536) (o+536) (code u v (j+1)) := by
  refine ⟨fun i a => ?_,pass h⟩
  have z := congrArg (fun n => Nat.testBit n i) (steps u v ⟨j,l⟩)
  change (evolve (pulse (code u v j)) 536 % 2^11).testBit i =
    (code u v (j+1)).testBit i at z
  rw [Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and] at z
  exact (probe h 536 i (by omega)).trans z

theorem lap (h : View x o (seed u v)) :
    View (run x 8576) (o+8576) (seed u v) := by
  have f (j : Nat) (l : j≤16) :
      View (run x (536*j)) (o+↑(536*j:Nat)) (code u v j) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,(initial u v).1]
      exact h
    | succ j ih =>
      have g := rotate (ih (by omega)) (by omega)
      rw [←run_add,show o+↑(536*j:Nat)+536=o+↑(536*(j+1):Nat) by omega,
        show 536*j+536=536*(j+1) by omega] at g
      exact g
  have b := f 16 (by decide)
  rw [(initial u v).2] at b
  exact b

theorem cruise (h : View x o (seed u v)) (k : Nat) :
    View (run x (8576*k)) (o+↑(8576*k:Nat)) (seed u v) := by
  induction k with
  | zero => rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero];exact h
  | succ k ih =>
    have a := lap ih
    rw [←run_add,show o+↑(8576*k:Nat)+8576=o+↑(8576*(k+1):Nat) by omega,
      show 8576*k+8576=8576*(k+1) by omega] at a
    exact a

end Rule30.Succinct.West.Wave.Pair
