import Rule30.SuccinctWestDockCode

/-! The whole eastern half returns after 32 blocks. The arbitrary
western continuation need never repeat. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local irreducible] Rule30.run

def View (x : Row) (o : Int) (a : Nat) : Prop :=
  (∀i : Nat,i<20 → x (o+↑i)=a.testBit i) ∧
  (∀i : Nat,x (o+20+↑i)=Packet.supply ↑i)

variable {x : Row} {o : Int} {a : Nat} {u v : Bool}

theorem covers (h : View x o a) (i : Nat) (l : i<4308) :
    (pulse a).testBit i=x (o+↑i) := by
  by_cases b : i<20
  · have t := join_left (L:=1) (j:=0) (x:=a) (y:=sheet 6) (by decide) b
    simpa only [bit,Nat.one_mul,Nat.add_zero,pulse,h.1 i b] using t
  have t := join_right (L:=1) (j:=0) (x:=a) (y:=sheet 6) (n:=20) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at t
  rw [pulse,t,sheetBit _ _ (by omega),show o+↑i=o+20+↑(i-20:Nat) by omega,h.2]

theorem probe (h : View x o a) (t i : Nat) (e : i+2*t<4308) :
    run x t (o+↑t+↑i)=(evolve (pulse a) t).testBit i := by
  rw [clock x o _ _ (covers h) t i e]
  congr 1
  omega

theorem pass (h : View x o a) (i : Nat) :
    run x 2144 (o+2144+20+↑i)=Packet.supply ↑i := by
  let s : Int := 3-(o+20)
  have eq (j : Int) (a : o+20≤j) : x j=pattern 4 s j := by
    have w := h.2 (j-(o+20)).toNat
    rw [show o+20+↑(j-(o+20)).toNat=j by omega] at w
    rw [w,Packet.supply,pattern,pattern,show 3+↑(j-(o+20)).toNat=s+j by unfold s;omega]
  have e : run x 2144 (o+2144+20+↑i)=run (pattern 4 s) 2144 (o+2144+20+↑i) :=
    light_cone fun j l _ => eq j (by omega)
  have p := Packet.drift s 268
  rw [e,p,Packet.supply,pattern,pattern]
  change Barrier.blue.testBit (((s+268+(o+2144+20+↑i))%67).toNat) =
    Barrier.blue.testBit ((((3:Int)+↑i)%67).toNat)
  congr 2
  unfold s
  omega

theorem rotate {j : Nat} (h : View x o (code u v j)) (l : j<32) :
    View (run x 2144) (o+2144) (code u v (j+1)) := by
  refine ⟨fun i a => ?_,pass h⟩
  have z := congrArg (fun n => Nat.testBit n i) (steps u v ⟨j,l⟩)
  change (evolve (pulse (code u v j)) 2144 % 2^20).testBit i =
    (code u v (j+1)).testBit i at z
  rw [Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and] at z
  exact (probe h 2144 i (by omega)).trans z

theorem lap (h : View x o (seed u v)) :
    View (run x 68608) (o+68608) (seed u v) := by
  have f (j : Nat) (l : j≤32) :
      View (run x (2144*j)) (o+↑(2144*j:Nat)) (code u v j) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,(initial u v).1]
      exact h
    | succ j ih =>
      have g := rotate (ih (by omega)) (by omega)
      rw [←run_add,show o+↑(2144*j:Nat)+2144=o+↑(2144*(j+1):Nat) by omega,
        show 2144*j+2144=2144*(j+1) by omega] at g
      exact g
  have b := f 32 (by decide)
  rw [(initial u v).2] at b
  exact b

theorem cruise (h : View x o (seed u v)) (k : Nat) :
    View (run x (68608*k)) (o+↑(68608*k:Nat)) (seed u v) := by
  induction k with
  | zero => rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero];exact h
  | succ k ih =>
    have a := lap ih
    rw [←run_add,show o+↑(68608*k:Nat)+68608=o+↑(68608*(k+1):Nat) by omega,
      show 68608*k+68608=68608*(k+1) by omega] at a
    exact a

theorem gate (h : View x o (seed u v)) :
    Packet.Holds x (o+13) u v false false false := by
  constructor
  · intro i l
    rw [show o+13+↑i=o+↑(13+i:Nat) by omega,h.1 _ (by omega)]
    exact seven u v ⟨i,l⟩
  intro i
  rw [show o+13+7=o+20 by omega]
  exact h.2 i

end Rule30.Succinct.West.Wave.Dock
