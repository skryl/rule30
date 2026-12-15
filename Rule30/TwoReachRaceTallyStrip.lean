import Rule30.TwoReachRaceTally

/-!
Place the elapsed register below an arbitrary arithmetic bank. The
same control tape starts the two operands at b and at the elapsed
phase z. The two inputs to the subsequent gate are the actual tap
and its immediate neighbor in the same run.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Ruler (frame)
open Transit.Front (Rays sample)

structure Setup where
  d : Fin 4
  ds : List (Fin 4)

namespace Setup
def bank (b : Setup) := Transfer.template b.d b.ds
def width (b : Setup) := b.ds.length
def start (b : Setup) := Transfer.floorRay b.width
def step (b : Setup) := Transfer.period b.width
def mult (b : Setup) := Transfer.scale b.width
def value (b : Setup) := Transfer.amount b.d b.ds
def handoff (b : Setup) := 5930+8*b.width
def lead (b : Setup) := 2*b.step
def buffer (b : Setup) := Direction.Cascade.aim b.bank (fun _ => false) b.start b.handoff b.lead
def origin (b : Setup) := Tally.base b.buffer (b.start-b.lead)
def ray (b : Setup) := Tally.ray b.buffer b.start b.lead b.step
def phase (b : Setup) (z : Nat) := frame b.origin (b.step*z)
def depth (b : Setup) (k : Nat) := (184-b.ray k).toNat
def read (b : Setup) (k u : Nat) := elapsed b.origin b.step b.ray u (k+1)

variable (b : Setup)

theorem period : Returns b.bank b.start b.step := Transfer.template.returns _ _

theorem positive : 0<b.step := Nat.mul_pos (by decide : 0<129280) (Transfer.scale.pos _)

theorem base (i : Int) (hi : b.start≤i) : b.buffer i=b.bank i :=
  Direction.Cascade.aim.outside _ _ _ _ _ _ (.inr hi)

theorem returns : Returns b.buffer b.start b.step := by
  intro j hi
  rw [Ruler.same b.base _ _ hi,b.base _ hi,b.period j hi]

theorem rays : Rays b.origin b.step b.ray := Tally.rays b.returns b.lead b.positive

theorem limit (k : Nat) :
    b.start-b.lead-1-2*(b.step*2^k:Nat)≤b.ray k ∧ b.ray k<b.start := by
  have g := Tally.range b.returns b.lead b.positive k
  exact ⟨g.1,g.2.1⟩

theorem depth_bound (k : Nat) :
    184-(b.depth k:Int)=b.ray k ∧
    b.depth k≤19+16*b.width+b.lead+2*(b.step*2^k) := by
  have a := b.limit k
  unfold start Transfer.floorRay at a
  unfold depth
  omega

theorem ordered {i k : Nat} (h : i≤k) : b.ray k≤b.ray i := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact Int.le_refl _
  exact Int.le_of_lt (Rays.earlier b.rays l)

theorem high (z : Nat) (i : Int) (l : b.start≤i) : b.phase z i=b.bank i :=
  (Tally.upper b.returns b.lead z i l).trans (b.base i l)

theorem top (z : Nat) (i : Int) (l : 184≤i) :
    b.phase z i=Direction.prepared false true false i := by
  rw [high b z _ (by unfold start Transfer.floorRay;omega)]
  exact Transfer.template.top _ _ _ l

theorem decoded {k z u : Nat} {x : Row}
    (eq : ∀ i, i≤k → x (b.ray i)=frame (b.phase z) u (b.ray i)) :
    b.read k u x=z%2^(k+1) := by
  apply Rays.unique b.rays (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro i hi
  have h := Rays.periodic b.rays 0 u (z%2^(k+1)) (k+1) (z/2^(k+1)) i hi
  rw [Nat.mod_add_div] at h
  apply h.symm.trans
  dsimp only
  rw [eq i (by omega),sample,phase,←Ruler.add]
  simp [Nat.add_comm u]

end Setup

def Packed (b : Setup) (x : Row) (k z : Nat) :=
  Equipped x false true false (b.depth k) (b.phase z)

variable {b : Setup} {x : Row} {k z n : Nat}

private theorem safe (v : Row) (i : Int) (t : Nat) :
    (Feedback.Five.FromRay.wide v i t).Safe := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  intro j u
  simp [Routing.Op.guard,Packet.agree,Routing.Op.reach,Feedback.Five.FromRay.wide,
    Plan.Packed.ones]

theorem Packed.bank (a : Packed b x k z) : Bank x b.d b.ds := by
  intro i lo hi
  have g := (b.limit k).2
  unfold Setup.start Transfer.floorRay at g
  unfold Transfer.width at lo
  have d := (b.depth_bound k).1
  unfold Setup.width at g
  have p : Routing.Op.Pins (Rotor.Front.shift (b.phase z) 184)
      (Transfer.width b.ds.length) (Rotor.Front.shift b.bank 184) :=
    fun j hj _ => b.high z _ (by unfold Setup.start Transfer.floorRay Setup.width
                                 unfold Transfer.width at hj
                                 omega)
  by_cases bot : i< -7567
  · rw [a i (by omega) hi,seat,seat]
    let op := Feedback.Five.FromRay.wide (control false true false) (-7567) 680
    have secure : op.Safe := safe _ _ _
    rw [Feedback.Five.FromRay.install,Feedback.Five.FromRay.install,if_pos bot,if_pos bot]
    exact Routing.Op.preserve secure p _
      (by change -(↑(2*680+Transfer.width b.ds.length:Nat):Int)≤_
          unfold Transfer.width
          omega) (by omega)
  rw [(Equipped.tap a) i (by omega) hi,seat,Feedback.Five.FromRay.high _ _ _ _ _ (by omega)]

theorem Packed.control (a : Packed b x k z) (i : Int) (lo : b.ray k≤i) :
    upper x false true false i=b.phase z i := by
  rw [Feedback.Five.Arrival.upper]
  split
  · exact Equipped.load a (by rw [(b.depth_bound k).1];exact lo) (by assumption)
  exact (b.top z i (by omega)).symm

theorem Packed.trace (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size n) x)
    {t : Nat} (ht : t<129280*n+5910) (i : Int) (lo : b.ray k≤i) (hi : i<201) :
    frame (inlet x) t i=frame (b.phase z) t i :=
  ((Equipped.tap a).screen r ht hi).trans (Ruler.same a.control _ _ lo)

end Rule30.Two.Reach.Race.Timed
