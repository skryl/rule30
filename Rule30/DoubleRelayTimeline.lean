import Rule30.DoubleRelayRows
import Rule30.DoubleRelaySource

/-!
All signed ticks of the two consecutive conditional debits. The
right-moving controller survives unchanged, with the stationary
C parity wire taking over at the two active commands.
-/
namespace Rule30.Double.Relay
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

variable (a : Bool)

def atTick (z : Int) := world (last a a a) (z-128)
def row (i : Int) := atTick a (64*i)
def value (z : Int) := if z%64=0 then (state a (z/64)).tag else 0

theorem after (z : Int) (t : Nat) : run (atTick a z) t=atTick a (z+t) := by
  rw [atTick,world.after,atTick,show z-128+↑t=z+↑t-128 by omega]

theorem start : atTick a 0=launch a := (epoch a).symm

theorem forward (t : Nat) : atTick a ↑t=run (launch a) t := by
  rw [← start,after,Int.zero_add]

theorem step_row (i : Int) : run (row a i) 64=row a (i+1) := by
  rw [row,after,row,show 64*i+↑(64:Nat)=64*(i+1) by omega]

theorem forever (i : Int) (n : Nat) : run (row a i) (64*n)=row a (i+n) := by
  rw [row,after,row,show 64*i+↑(64*n:Nat)=64*(i+↑n) by omega]

theorem left (i : Int) : Four.Signed.West (row a i) (Borrow.cut (i-2)+64*(i-2)) := by
  rw [row,atTick,show 64*i-128=64*(i-2) by omega]
  exact world.west _ _

theorem station (i : Int) (hi : i=0 ∨ i=1 ∨ i=2) :
    Reading (row a i) (state a i) := by
  obtain ⟨p,q,r⟩ := measure (ready a) a a
  rcases hi with rfl|rfl|rfl
  · rw [row,Int.mul_zero,start,at_zero]
    exact p
  · rw [row,show (64:Int)*1=↑(64:Nat) by decide,forward,(gates a).2.2.1,at_one]
    exact q
  rw [row,show (64:Int)*2=↑(128:Nat) by decide,forward,(gates a).2.2.2,at_two]
  rwa [terminal,show finish a a a=exitState by cases a <;> decide] at r

private def prep := power 1968 (port (initial a))
private def tag (_ : Nat) : Fin 4 := if a then 1 else 3

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem generated : head a=Double.program (prep a) 0 (tag a) := by
  cases a <;> decide +kernel

private theorem high : head a >>> 80=port (initial a) := by
  cases a <;> decide +kernel

private theorem prelude (d : Nat) (hd : 0<d) : Report (atTick a (-↑d)) 0 := by
  obtain ⟨q,h⟩ := world.strip (last a a a) (-↑d-128) 0
  change Strip (atTick a (-↑d)) 0 q at h
  have g := strip_after h d
  rw [after,show -(d:Int)+↑d=0 by omega,start] at g
  have e := strip_unique g (drop (above a) d)
  apply Report.absent
  rw [alarm_word h]
  by_cases near : d<80
  · rw [generated] at e
    rw [(program_read (prep a) 0 (tag a) near e).2,scheduled,if_neg (by omega)]
    simp
  obtain ⟨r,rfl⟩ : ∃ r, d=80+r := ⟨d-80,by omega⟩
  rw [Nat.shiftRight_add,high] at e
  by_cases hr : r<28
  · have u : q=power (1968-r) (port (initial a)) >>> r := by
      apply power_inj (n:=80+r)
      rw [e,← power_shift,← power_plus,show 1968-r+(80+r)=2048 by omega,power_sweep,
        port,Mask.code_period]
    rw [u,power_sweep]
    exact Mask.code_clean unmasked (upper (initial a)) ⟨r,hr⟩
  have w : port (initial a) >>> r=0 := Nat.shiftRight_eq_zero _ _
    (Nat.lt_of_lt_of_le (Mask.code_lead unmasked (upper (initial a))).2
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have zero (n : Nat) : power n 0=0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [w,← zero (80+r)] at e
  rw [power_inj e]
  decide

private theorem pulse {x : Row} (e : run x 1 9=a) : Pulse.drive x a=run x 1 := by
  funext j
  by_cases b : j=9
  · subst j
    exact e.symm
  rw [Pulse.drive,if_neg b]
  rfl

private theorem gaps (t : Nat) (ht : t<63) :
    Report (atTick a (1+↑t)) 0 ∧ Report (atTick a (65+↑t)) 0 := by
  have u := between (ready a) a a t ht
  have h : run (run (launch a) 64) 1 9=a := by
    rw [← run_add]
    exact (gates a).2.1
  rw [pulse a (gates a).1,← (gates a).2.2.1,pulse a h,← run_add,← run_add,← run_add] at u
  rw [show 1+(t:Int)=↑(1+t:Nat) by omega,show 65+(t:Int)=↑(64+(1+t):Nat) by omega,forward,forward]
  exact u

private theorem tail (z : Int) (hz : 128<z) : Report (atTick a z) 0 := by
  rw [atTick,show z-128=↑(z-128).toNat by omega,world.pos,← terminal]
  exact silent a a a (by omega)

theorem value_at (i : Int) : value a (64*i)=(state a i).tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

/-- Exact detection at every tick, including the unbounded past. -/
theorem track (z : Int) : Report (atTick a z) (value a z) := by
  by_cases p : z<0
  · have z0 : value a z=0 := by
      have := positive a (z/64) (by omega)
      rw [value]
      split
      · rw [State.tag_eq_zero];omega
      rfl
    rw [z0,show z= -↑(-z).toNat by omega]
    exact prelude a _ (by omega)
  by_cases f : 128<z
  · have z0 : value a z=0 := by
      rw [value]
      split
      · have := negative a (z/64) (by omega)
        rw [State.tag_eq_zero];omega
      rfl
    rw [z0]
    exact tail a z f
  by_cases edge : z%64=0
  · obtain ⟨i,rfl⟩ : ∃ i, z=64*i := ⟨z/64,by omega⟩
    rw [value_at]
    exact (station a i (by omega)).report
  rw [value,if_neg edge]
  by_cases h : z<64
  · rw [show z=1+↑(z-1).toNat by omega]
    exact (gaps a _ (by omega)).1
  rw [show z=65+↑(z-65).toNat by omega]
  exact (gaps a _ (by omega)).2

theorem report (i : Int) : Report (row a i) (state a i).tag := by
  rw [row,← value_at]
  exact track _ _

def position (i : Int) := 80+64*i

/-- All 28 controller rays and their blank exterior at every command. -/
theorem controller (i : Int) : Strip (row a i) (position i) (port (state a i)) := by
  have origin : Strip (row a 0) (position 0) (port (state a 0)) := by
    rw [row,Int.mul_zero,start,at_zero,← high]
    exact drop (above a) 80
  by_cases h : 0≤i
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, i=n := ⟨i.toNat,by omega⟩
    clear h
    induction n with
    | zero => exact origin
    | succ n ih =>
      have e := strip_after ih 64
      rw [step_row,port_step,show position ↑n+↑(64:Nat)=position (↑n+1) by
        unfold position;omega] at e
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega]
      exact e
  obtain ⟨n,rfl⟩ : ∃ n : Nat, i= -↑n := ⟨(-i).toNat,by omega⟩
  clear h
  induction n with
  | zero => simpa using origin
  | succ n ih =>
    let i : Int := -↑(n+1:Nat)
    obtain ⟨v,b⟩ := world.strip (last a a a) (64*i-128) (position i)
    change Strip (row a i) (position i) v at b
    have e := strip_after b 64
    rw [step_row,show position i+↑(64:Nat)=position (i+1) by unfold position;omega,
      show i+1= -↑n by unfold i;omega] at e
    have d := strip_unique e ih
    rw [← show i+1= -↑n by unfold i;omega,← port_step] at d
    rw [power_inj d] at b
    exact b

theorem right (i : Int) : ∀ j>107+64*i, row a i j=false := by
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=position i+↑k :=
    ⟨(j-position i).toNat,by unfold position;omega⟩
  rw [controller a i]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (Mask.code_lead unmasked (upper (state a i))).2
    (Nat.pow_le_pow_right (by decide) (by unfold position at hj;omega)))

end Rule30.Double.Relay
