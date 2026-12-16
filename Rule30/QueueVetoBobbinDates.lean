import Rule30.QueueVetoBobbinCount

/-! A width-only alignment. The raw 21-cell table has a 2^15
period bound. Two periods per clock tick line up the decision
rank with the verified late selector circuit. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

def socket : Copper.GuardFork.Socket := ⟨program,0,0,0⟩
def rate := socket.period*2
def scale (n : Nat) := 2^index n
def size (n : Nat) := 2^extent n
def unit (n : Nat) := rate*scale n
def half (n : Nat) := rate*2^(index n+1)
def flight (n : Nat) := Window.flight (width n)
def cutAt (n : Nat) := Window.cut (width n)
def resolve (n : Nat) := Window.resolve (width n)
def offset (n k : Nat) := size n-Window.size (width n)+k
def release (n k : Nat) := Window.release (width n) (offset n k)
def opening (n k : Nat) := release n k-resolve n
def land (n k : Nat) := release n k+flight n
def trigger (n k : Nat) := land n k+2
def tick (w : Word) := rate*moment w

theorem speed : 0<rate := Nat.mul_pos socket.clock.positive (by decide)
theorem rpm : rate=socket.period*2 := rfl
theorem rateEq : rate=2^16 := by
  have a : 3≤Nat.log2 11 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 11<4 := (Nat.log2_lt (by decide)).mpr (by decide)
  rw [rate,Copper.GuardFork.Socket.period,Copper.GuardFork.Socket.power,
    show socket.halves=11 from rfl,show Nat.log2 11=3 by omega]

theorem priorRate : Window.rate=2^42 := by
  have a : 5≤Nat.log2 36 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 36<6 := (Nat.log2_lt (by decide)).mpr (by decide)
  rw [Window.rate,Copper.GuardFork.Socket.period,Copper.GuardFork.Socket.power,
    show Window.socket.halves=36 from rfl,show Nat.log2 36=5 by omega]

theorem cycle (n : Nat) : unit n=Window.unit (width n) := by
  rw [unit,scale,rateEq,Window.unit,Window.scale,priorRate,
    ←Nat.pow_add,←Nat.pow_add,growth,Window.growth]
  congr 1
  unfold width;omega

theorem big (n : Nat) : 16≤size n :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 4≤extent n by unfold extent;omega)
theorem enough (n : Nat) : 100+resolve n≤unit n := by
  rw [cycle];exact Window.enough _

theorem duration (n : Nat) : half n=2*unit n ∧ flight n=4*unit n := by
  refine ⟨?_,by rw [cycle];exact (Window.duration _).2⟩
  rw [half,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2];rfl

theorem week (n k : Nat) : release n k=unit n*(1+4*(size n+1+k)) := by
  have h : Window.size (width n)≤size n := Nat.pow_le_pow_right
    (by decide : 0<2) (by unfold Window.extent width extent;omega)
  rw [release,Window.week,cycle,offset,show Window.size (width n)+1+
    (size n-Window.size (width n)+k)=size n+1+k by omega]

theorem follow (w : Word) (k : Nat) : tick w<opening w.length k := by
  let n := w.length
  have g := (Queue.Binary.bounds (tape w)).2
  rw [(front w).2.1,Nat.pow_succ] at g
  have z := Nat.mul_le_mul_left (unit n)
    (show 2*body (tape w)+5+4≤1+4*(size n+1+k) by unfold n size;omega)
  rw [Nat.mul_add (unit n) (2*body _+5)] at z
  have y := enough n
  rw [opening,week,tick,moment,age,←Nat.mul_assoc]
  change unit n*(2*body (tape w)+5)<unit n*(1+4*(size n+1+k))-resolve n
  omega

theorem opened (n k : Nat) : opening n k+resolve n=release n k := by
  have g : unit n≤release n k := by rw [week];exact Nat.le_mul_of_pos_right _ (by omega)
  have := enough n
  unfold opening;omega

theorem residue (w : Word) (k : Nat) :
    ∃ m, release w.length k=tick w+half w.length*(2*m+(parity w).toNat) := by
  let n := w.length
  obtain ⟨u,e⟩ := (front w).2.2
  have g := (Queue.Binary.bounds u).2
  rw [←(show ((!(parity w))::u).length=u.length+1 from rfl),←e,(front w).2.1] at g
  refine ⟨size n-1+k-body u,?_⟩
  rw [week,tick,moment,age,←Nat.mul_assoc,(duration _).1,Nat.mul_comm 2 (unit _),
    Nat.mul_assoc (unit _),e,body]
  change unit n*_=unit n*_+unit n*_
  rw [←Nat.mul_add]
  congr 1
  cases parity w <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,
    Bool.toNat_false] <;> unfold n size <;> omega

theorem latest (n k : Nat) (l : k≤size n) :
    trigger n k+72<unit n*size n*42 := by
  have a := enough n
  have h := Nat.mul_le_mul_left (unit n) (show 1+4*(size n+1+k)+4+1≤size n*42 by
    have := big n;omega)
  rw [Nat.mul_add _ _ 1,Nat.mul_add _ _ 4,Nat.mul_one,←Nat.mul_assoc (unit n) (size n)] at h
  rw [trigger,land,week,(duration _).2]
  omega

end Rule30.QueueVeto.Bobbin
