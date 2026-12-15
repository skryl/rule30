import Rule30.DoubleTapeProbeRetain

/-! The two-bit phase extends to an exact three-bit decrement.
An extra copy or complement of its low bit separates the high bit
from the other two. This selects decrement or addition of three. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def code (r : Bool) (d : Digit) (b : Bool) :=
  240+8*(d.val%2)+4*(d.val/2)+2*((d.val%2+r.toNat)%2)+b.toNat
def delta (r : Bool) := if r then 3 else 7
def amount (d : Digit) (b : Bool) := d.val+4*b.toNat
def read (x : Row) := value x+4*(x (-10)).toNat
def Ready (x : Row) (r : Bool) (d : Digit) (b : Bool) (n : Nat) :=
  Stored x false n ∧ Fits x (-10) 8 (code r d b)
def init (r : Bool) (d : Digit) (b : Bool) (n : Nat) :=
  row (fun j => if j< -10 then false else (code r d b).testBit (j+10).toNat) false n
def set (x : Row) (r : Bool) (d : Digit) (b : Bool) : Row := fun j =>
  if -10≤j ∧ j< -6 then (code r d b).testBit (j+10).toNat else x j
def carry (r : Bool) (d : Digit) (b : Bool) := b ^^ decide (d=0) ^^ r

private def table (r : Bool) (i : Nat) := if r then
  [1010,299,518,42,1021,291,526,32,1015,301,513,47,1017,292,520,36,
   1011,298,519,43,1020,290,527,33,1014,300,512,46,1016,293,521,37][i%32]!
  else
  [1008,296,516,40,1022,288,524,34,1013,302,515,45,1018,295,522,38,
   1009,297,517,41,1023,289,525,35,1012,303,514,44,1019,294,523,39][i%32]!
private def index (r : Bool) (d : Digit) (b : Bool) : Fin 32 :=
  ⟨((if r then 28 else 12)*d.val+16*b.toNat)%32,by omega⟩
private def script (r : Bool) := combine (fun i => table r i ||| (eastBlock false <<< 10)) 6485 32
private def low := combine (fun _ => 1023) 6485 32
private def goal (r : Bool) := combine (fun i => table r (i+1)) 6485 32
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem packed (r : Bool) : ((evolve (script r) 3232) &&& low)=goal r := by
  decide +revert +kernel

private theorem chain (r : Bool) (i : Fin 32) : Link 10 (table r i.val) (table r (i+1).val) := by
  apply parallel (base:=6485*i.val) _ _ _ (packed r) <;> decide +revert +kernel

private def walk (i : Fin 32) : Nat → Fin 32
  | 0 => i
  | n+1 => walk i n + 1

variable {x : Row} {d : Digit} {r b : Bool} {n i : Nat}

private theorem travel {i : Fin 32} (h : Phase x 10 (table r i.val)) (n : Nat) :
    Phase (frame x (3232*n)) 10 (table r (walk i n).val) := by
  induction n with
  | zero => simpa [Ruler.origin,walk] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,walk]
    exact ih.jump ((show ∀ u, ∀ k : Fin 32, table u k.val<2^10 by decide +kernel) r _) (chain r _)

theorem init.ready (r : Bool) (d : Digit) (b : Bool) (n : Nat) : Ready (init r d b n) r d b n := by
  refine ⟨row.stored ..,?_⟩
  intro j hi
  rw [init,row,if_pos (by omega),if_neg (by omega),show ((-10:Int)+↑j+10).toNat=j by omega]

theorem set.high (x : Row) (r : Bool) (d : Digit) (b : Bool) (j : Int) (lo : -6≤j) :
    set x r d b j=x j := if_neg (by omega)

theorem Ready.same {y : Row} (h : Ready x r d b n) (e : ∀ j≥(-10:Int), y j=x j) :
    Ready y r d b n :=
  ⟨h.1.same (fun _ _ => e _ (by omega)),fun i hi => (e _ (by omega)).trans (h.2 _ hi)⟩

theorem Ready.change (h : Ready x r d b n) (t : Bool) (v : Digit) (q : Bool) :
    Ready (set x t v q) t v q n := by
  refine ⟨h.1.same (fun _ _ => set.high x t v q _ (by omega)),?_⟩
  intro i hi
  by_cases a : i<4
  · rw [set,if_pos (by omega),show ((-10:Int)+↑i+10).toNat=i by omega]
  have f : ∀ t, ∀ s : Digit, ∀ u : Bool, ∀ j : Fin 8, 4≤j.val →
      (code t s u).testBit j.val=true := by decide +kernel
  rw [set.high _ _ _ _ _ (by omega),h.2 i hi,f r d b ⟨i,hi⟩ (by dsimp;omega),
    f t v q ⟨i,hi⟩ (by dsimp;omega)]

theorem Ready.low (h : Ready x r d b n) : Wheel.Ready x d n := by
  refine ⟨h.1,?_⟩
  have f : ∀ t, ∀ s : Digit, ∀ u : Bool, ∀ j : Fin 6,
      (code t s u).testBit (j.val+2)=(word s).testBit j.val := by decide +kernel
  intro j hj
  rw [show (-8:Int)+↑j= -10+↑(j+2:Nat) by omega,h.2 _ (by omega)]
  exact f r d b ⟨j,hj⟩

theorem Ready.high (h : Ready x r d b n) : x (-10)=b :=
  (h.2 0 (by decide)).trans
    ((show ∀ t, ∀ s : Digit, ∀ u : Bool, (code t s u).testBit 0=u by decide +kernel) r d b)

theorem Ready.read (h : Ready x r d b n) : Bank.read x=amount d b := by
  rw [Bank.read,h.low.read,h.high];rfl

private theorem phase (h : Ready x r d b n) : Phase (clearEast x) 10 (table r (index r d b).val) := by
  refine ⟨?_,h.low.phase.2⟩
  have a : Fits x (-2) 2 3 := by
    intro i hi
    have g : Fits x (-2) 12 3415 := h.1.probe.1.now
    exact (g i (by omega)).trans
      ((show ∀ j : Fin 2, (3415:Nat).testBit j.val=(3:Nat).testBit j.val by decide) ⟨i,hi⟩)
  have f := h.2.join a ((show ∀ t, ∀ j : Digit, ∀ q, code t j q<2^8 by decide) r d b)
  have e : ∀ t, ∀ j : Digit, ∀ q, table t (index t j q).val=code t j q ||| (3 <<< 8) :=
    by decide +kernel
  intro j hi
  rw [clearEast,if_pos (by omega),e]
  exact f j hi

theorem Ready.tick (h : Ready x r d b (n+1)) :
    Ready (frame x 64640) r (pred d) (carry r d b) n := by
  have a := travel (phase h) 20
  have f : ∀ t, ∀ j : Digit, ∀ q, LowEq (table t (walk (index t j q) 20).val)
      (code t (pred j) (carry t j q)) 8 := by decide +kernel
  refine ⟨h.1.tick,?_⟩
  intro j hj
  rw [h.1.west (m:=1) (by omega) _ (by decide) _ (by omega)]
  exact (a.1 j (by omega)).trans ((f r d b).read j hj)

theorem amount.pred (r : Bool) (d : Digit) (b : Bool) :
    amount (Wheel.pred d) (carry r d b)=(amount d b+delta r)%8 := by decide +revert +kernel

theorem Ready.advance (h : Ready x r d b n) (le : i≤n) :
    ∃ u g, Ready (frame x (duration i)) r u g (n-i) ∧
      amount u g=(amount d b+delta r*i)%8 := by
  induction i with
  | zero =>
    rw [show duration 0=0 by rfl,Ruler.origin,Nat.sub_zero,Nat.mul_zero,Nat.add_zero]
    exact ⟨d,b,h,(Nat.mod_eq_of_lt ((show ∀ j : Digit, ∀ q, amount j q<8 by decide) d b)).symm⟩
  | succ i ih =>
    obtain ⟨u,g,t,a⟩ := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega] at t
    rw [show duration (i+1)=duration i+64640 by unfold duration;omega,Ruler.add]
    refine ⟨_,_,t.tick,?_⟩
    rw [amount.pred,a,Nat.mul_succ]
    omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
