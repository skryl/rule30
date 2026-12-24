import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive

/-! One fixed clock, two independent literal gate inputs and
an unrestricted higher suffix. The clock alternates an idle
pulse with a complement pulse. It never supplies the value
to be stored. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray Agree)

def turn (n : Nat) := decide (n%2=1)

def wave (t : Nat) := shape (turn (t/span)) (t%span)

def pins (c d : Bool) (e : Row) : Row := fun i =>
  if i≤58272 then initial wave false i else if i≤58287 then input false false c d i else e i

theorem cycle : Period wave (span*2) := by
  intro t
  rw [wave,wave,Nat.add_mul_div_left _ _ positive,Nat.add_mul_mod_self_left,turn,turn,
    show (t/span+2)%2=t/span%2 by omega]

theorem fixed :
    ∃u v : Nat,0<v ∧ u+v≤2^(2*(span*2)) ∧ ∀c d : Bool,∀e : Row,
      ∀j : Int,j≤58272-↑u → pins c d e (j-↑v)=pins c d e j := by
  obtain ⟨u,v,h,b,g⟩ := backPeriodic (Nat.mul_pos positive (by decide)) cycle
  refine ⟨u,v,h,b,?_⟩
  intro c d e j l
  rw [pins,pins,if_pos (by omega),if_pos (by omega),initial,initial,
    if_pos (by omega),if_pos (by omega),
    show ((58272:Int)-(j-↑v)).toNat=(58272-j).toNat+v by omega,g _ (by omega)]

theorem two (c d : Bool) (e : Row) :
    pins c d e 58285=c ∧ pins c d e 58284=d :=
  ⟨(prepared false false c d).third,(prepared false false c d).fourth⟩

theorem other (c d : Bool) (e : Row) (i : Int) (a : i≠58285) (b : i≠58284) :
    pins c d e i=pins false false e i := by
  simp only [pins]
  split
  · rfl
  rename_i l
  split
  · exact Twin.fixed _ _ _ _ i (by omega) (by omega) a b
  rfl

theorem east (c d : Bool) (e : Row) (j : Int) (a : 58287<j) : pins c d e j=e j := by
  rw [pins,if_neg (by omega),if_neg (by omega)]

theorem generated (c d : Bool) (e : Row) (t : Nat) :
    port (pins c d e) t=wave t := by
  have a : Agree 58272 (pins c d e) (initial wave false) :=
    fun _ l => by rw [pins,if_pos l]
  rw [port,a.after t 58271 (by decide),a.after t 58272 (by decide)]
  exact produced _ _ _

theorem current (c d : Bool) (e : Row) (n : Nat) :
    present (board (pins c d e) n) (turn n) := by
  intro u l
  rw [board,port,←Carrier.add]
  refine (generated c d e (span*n+u)).trans ?_
  rw [wave,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.add_comm,
    Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt l,Nat.zero_add]

theorem start (c d : Bool) (e : Row) : present (pins c d e) false := by
  have g := current c d e 0
  rwa [show board (pins c d e) 0=pins c d e by funext i;simp [board,ray,Rule30.run]] at g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
