import Rule30.QuickStopQueueCut

/-! Ten variable sites immediately east of the twenty-cell
entrance. A profile names the entire initial row through site 30.
No condition is placed on the rest of the eastern half-line. -/
namespace Rule30.Quick.Stop.Free.Port.Map

def key (i : Nat) := 0xa5a8e+2^20*i
def fill (i y : Nat) := key i+2^30*y
def row (i y : Nat) := seedRow (fill i y)
def Profile (x : Row) (i : Nat) := Primed x ∧ Upper x 30 (key i)

theorem short {i : Nat} (l : i<1024) : key i<2^30 := by unfold key;omega

theorem member (i y : Nat) : Profile (row i y) i := by
  refine ⟨init (by unfold fill key;omega),?_⟩
  intro j h
  rw [row,seedRow,Decade.east,Agree.truncate _ 30 _ h,Agree.truncate (key i) 30 _ h,
    fill,Nat.add_mul_mod_self_left]

theorem profile {x : Row} (a : Primed x) : ∃ i,i<1024 ∧ Profile x i := by
  obtain ⟨z,h,l⟩ := Upper.witness x 30
  have e : z%2^20=0xa5a8e := by
    change z%2^20=0xa5a8e%2^20
    apply Twenty.equal_mod
    intro i hi
    have m := congrArg (fun v : Nat => v.testBit (i+1)) (a.2.trans (init (z:=0xa5a8e) (by decide)).2.symm)
    dsimp only at m
    rw [←Agree.truncate _ 21 _ (by omega),←Agree.truncate _ 21 _ (by omega),
      low_bit _ (by omega),low_bit _ (by omega),move,move,
      show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,h _ (by omega),seedRow,Decade.east] at m
    exact m
  refine ⟨z/2^20,by omega,a,?_⟩
  rw [show key (z/2^20)=z by unfold key;omega]
  exact h

theorem residue {x : Row} {w z y : Nat} (h : Upper x w z) (g : Upper x w y) :
    z%2^w=y%2^w :=
  Twenty.equal_mod (fun i l => (h i l).symm.trans (g i l))

theorem unique {x : Row} {i j : Nat} (m : i<1024) (l : j<1024)
    (a : Profile x i) (b : Profile x j) : i=j := by
  have v := residue a.2 b.2
  rw [Nat.mod_eq_of_lt (short m),Nat.mod_eq_of_lt (short l)] at v
  unfold key at v;omega

theorem extend {x : Row} {w z : Nat} (h : Upper x w z) (l : z<2^w) :
    ∃ b : Bool,Upper x (w+1) (entry w z b) := by
  obtain ⟨y,g,m⟩ := Upper.witness x (w+1)
  have e : y%2^w=z%2^w := residue (fun i a => g i (Nat.lt_succ_of_lt a)) h
  obtain ⟨b,v⟩ := Stop.append y w
  rw [Nat.mod_eq_of_lt m,e,Nat.mod_eq_of_lt l] at v
  exact ⟨b,by rw [←v];exact g⟩

theorem trim {x : Row} {w z y d : Nat} (h : Upper x w z) (l : d≤w) (e : z%2^d=y) :
    Upper x d y := fun i a => by rw [←e,h i (by omega),←Agree.truncate _ d i a]

theorem tap {x : Row} {w z : Nat} (h : Upper x w z) (l : 26≤w) :
    delay x=choose (sample z) := by
  have g : ∀ j : Fin 128,choose j.val=choose (j.val%64) := by decide +kernel
  have u : operand x<128 := Nat.mod_lt _ (by decide)
  have v : sample z<128 := Nat.mod_lt _ (by decide)
  have p : operand x%64=sample z%64 := by
    apply Twenty.equal_mod (n:=6)
    intro i e
    rw [bit _ (by omega),sample,show 128=2^7 by decide,←Agree.truncate _ _ i (by omega),
      Nat.testBit_shiftRight,show (21:Int)+↑i=1+↑(20+i:Nat) by omega,h _ (by omega)]
  exact (g ⟨_,u⟩).trans ((congrArg choose p).trans (g ⟨_,v⟩).symm)

theorem now {x : Row} {i : Nat} (a : Profile x i) : delay x=choose (i%128) := by
  rw [tap a.2 (by decide),sample,Nat.shiftRight_eq_div_pow,key]
  congr 1;omega

theorem drive {x : Row} (a : Primed x) {k : Nat} (p : ∀ j<k,issued x j=false)
    (t : Nat) (l : t<11*k) : run x t 0=(0x7c3:Nat).testBit (t%11) := by
  have v := (a.visit (k:=t/11) (fun j e => p _ (by omega))).clock (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at v
  exact v

end Rule30.Quick.Stop.Free.Port.Map
