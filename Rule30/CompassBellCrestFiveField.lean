import Rule30.CompassBellCrestFiveEffect

/-! The recurring zero-instruction stock has a western period 12238.
One step on the isolated periodic row is a shift by 3766. A 010
occurs within 128 starts of every site. -/
namespace Rule30.HiddenTile.Difference.Pivot.Five.Tail

set_option exponentiation.threshold 25000

def period := Stock.stamp false % 2^12238
def twice := 2^12238*period+period
def field (j : Int) : Row := fun i => period.testBit ((i-j)%12238).toNat

def marks := (twice >>> 1) &&& ((twice ||| (twice >>> 2)) ^^^ (2^24476-1))

def spread : Nat → Nat
  | 0 => marks
  | u+1 => spread u ||| (spread u >>> 2^u)

theorem checked :
    tick twice % 2^12238=(twice >>> 3767)%2^12238 ∧
    spread 7%2^12238=2^12238-1 := by decide +kernel

theorem read (i : Nat) (hi : i<24476) :
    twice.testBit i=period.testBit (i%12238) := by
  have h : period<2^12238 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [twice,Nat.testBit_two_pow_mul_add _ h]
  split
  next l => rw [Nat.mod_eq_of_lt l]
  next => rw [show i%12238=i-12238 by omega]

theorem maps (j : Int) : step (field j)=field (j-3766) := by
  funext i
  let k := ((i-1-j)%12238).toNat
  have l : k<12238 := by unfold k;omega
  have a := congrArg (fun v : Nat => v.testBit k) checked.1
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight] at a
  rw [tick_bit,read _ (by omega),read _ (by omega),read _ (by omega),read _ (by omega)] at a
  rw [step,field,field,field,field]
  rw [show ((i-1-j)%12238).toNat=k%12238 by unfold k;omega,
    show ((i-j)%12238).toNat=(k+1)%12238 by unfold k;omega,
    show ((i+1-j)%12238).toNat=(k+2)%12238 by unfold k;omega,
    show ((i-(j-3766))%12238).toNat=(3767+k)%12238 by unfold k;omega]
  exact a

theorem marked {i : Nat} (hi : i<12238+128) (ok : marks.testBit i=true) :
    period.testBit (i%12238)=false ∧ period.testBit ((i+1)%12238)=true ∧
      period.testBit ((i+2)%12238)=false := by
  have v : (2^24476-1:Nat).testBit i=true := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
  rw [marks,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,v,Nat.add_comm 1 i,Nat.add_comm 2 i,read _ (by omega),
    read _ (by omega),read _ (by omega)] at ok
  cases p : period.testBit (i%12238) <;> cases q : period.testBit ((i+1)%12238) <;>
    cases r : period.testBit ((i+2)%12238) <;> simp_all

theorem witness {i u : Nat} (h : (spread u).testBit i=true) :
    ∃ k,i≤k ∧ k<i+2^u ∧ marks.testBit k=true := by
  induction u generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,by simp,h⟩
  | succ u ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rw [Nat.pow_succ]
    rcases h with h|h
    · obtain ⟨k,p,q,e⟩ := ih h
      exact ⟨k,p,by omega,e⟩
    obtain ⟨k,p,q,e⟩ := ih h
    exact ⟨k,by omega,by omega,e⟩

theorem gap (j b : Int) :
    ∃p,b-130≤p ∧ p+2<b ∧ field j p=false ∧ field j (p+1)=true ∧ field j (p+2)=false := by
  let i := ((b-130-j)%12238).toNat
  have l : i<12238 := by unfold i;omega
  have a := congrArg (fun v : Nat => v.testBit i) checked.2
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_two_pow_sub_one] at a
  obtain ⟨k,h,g,e⟩ := witness a
  have t := marked (by omega) e
  refine ⟨b-130+↑k-↑i,by omega,by omega,?_⟩
  unfold field
  rw [show ((b-130+↑k-↑i-j)%12238).toNat=k%12238 by unfold i;omega,
    show ((b-130+↑k-↑i+1-j)%12238).toNat=(k+1)%12238 by unfold i;omega,
    show ((b-130+↑k-↑i+2-j)%12238).toNat=(k+2)%12238 by unfold i;omega]
  exact t

end Rule30.HiddenTile.Difference.Pivot.Five.Tail
