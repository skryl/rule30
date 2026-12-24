import Rule30.BobbinLogicTailPrimeEpochSwitchScanFlat

/-! Constant inlet and arbitrary finite independent data. The initial
patch comes from the desired logical word alone. One physical bit sets
the inlet. There is no time-dependent signal supplied from outside. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 5000000

def inlet (c : Bool) : Nat → Port := fun _ => (c,false)

def strip (v : Word) (n : Nat) (outer : Row) (c : Bool) : Row := fun z =>
  if 0≤z then false else
  if z= -1 then c else
  if z < -(1+2*↑n) then outer z else
    let j := (-z-2).toNat
    let u := get (simultaneous v (j/2))
    if j%2=0 then u.2 else u.1

theorem outside (v : Word) (n : Nat) (outer : Row) (c : Bool) :
    (∀z : Int, 0≤z → strip v n outer c z=false) ∧
    (∀z : Int, z < -(1+2*↑n) → strip v n outer c z=outer z) := by
  refine ⟨fun _ h => if_pos h,fun z h => ?_⟩
  rw [strip,if_neg (by omega),if_neg (by omega),if_pos h]

theorem only (v : Word) (n : Nat) (outer : Row) (z : Int) (h : z≠ -1) :
    strip v n outer false z = strip v n outer true z := by
  simp only [strip,if_neg h]

theorem east {x : Row} (h : ∀z : Int, 0≤z → x z=false) (t : Nat) (z : Int)
    (l : ↑t≤z) : Rule30.run x t z=false := by
  induction t generalizing z with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,step,localRule,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem steady {x : Row} (h : ∀z : Int, 0≤z → x z=false) (t : Nat) :
    Rule30.run x t (↑t-1)=x (-1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,step,localRule,show (↑(t+1:Nat):Int)-1=↑t by omega,ih,
      east h t _ (by omega),east h t _ (by omega)]
    simp

theorem fixed (v : Word) (n : Nat) (outer : Row) (c : Bool) :
    ports (ordinary (strip v n outer) 0) c 1 0 = inlet c := by
  have h := (outside v n outer c).1
  funext t
  rw [ports,front,Nat.zero_add,ordinary,ordinary,Int.zero_add,Int.natCast_one,steady h,
    east h t _ (by omega)]
  rfl

theorem loaded (v : Word) (n : Nat) (outer : Row) (c : Bool) :
    Agree n (rowWord (ordinary (strip v n outer) 0) c 1 0) (simultaneous v) := by
  intro i hi
  have e : get (rowWord (ordinary (strip v n outer) 0) c 1 0 i)=get (simultaneous v i) := by
    rw [rawPair,ordinary,ordinary,run]
    have a : (0: Int)+↑(0:Nat)-↑(1+2*i+2:Nat)= -(2*↑i+3) := by omega
    have b : (0: Int)+↑(0:Nat)-↑(1+2*i+1:Nat)= -(2*↑i+2) := by omega
    rw [a,b,strip,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      strip,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    dsimp only
    rw [if_neg (by omega),if_pos (by omega),
      show (-(-(2*(↑i:Int)+3))-2).toNat/2=i by omega,
      show (-(-(2*(↑i:Int)+2))-2).toNat/2=i by omega]
  exact (stored _).symm.trans ((congrArg store e).trans (stored _))

theorem initial (v : Word) (n : Nat) (outer : Row) (c : Bool) :
    Agree n (word (ordinary (strip v n outer) 0) c 1 0) v := by
  rw [←same_width,flatten (follows _ _)]
  exact loaded _ _ _ _

/-- All n cells of the evolving autonomous word are represented in the
same 2n physical rays, sampled simultaneously, for every tick. -/
theorem forever (v : Word) (n : Nat) (outer : Row) (c : Bool) (t : Nat) :
    let w := ordinary (strip v n outer) 0
    Agree n (word w c 1 t) (evolve (inlet c) v t) ∧
    Agree n (rowWord w c 1 t) (simultaneous (evolve (inlet c) v t)) := by
  let w := ordinary (strip v n outer) 0
  have h : Agree n (word w c 1 t) (evolve (inlet c) v t) := by
    have e := whole (follows (strip v n outer) 0) c (by decide : 1≤1) 0 t
    rw [Nat.zero_add,fixed] at e
    rw [show word w c 1 t=_ from e,no_return]
    exact initial _ _ _ _
  refine ⟨h,?_⟩
  rw [←flatten (follows _ _),same_width]
  exact h

end Rule30.WriteChain.Scan
