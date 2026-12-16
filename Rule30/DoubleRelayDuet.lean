import Rule30.DoubleRelayKillPinRingNand

/-!
Four station labels release two independent raw cells with one high
guard. At this cut the entire lower row can be prescribed. The two
identical five-tick commands work for every eastern continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Two.Feedback Rule30.Packet Routing Routing.Op
open Rule30.Plan.Packed (join pack_bit pack_lt)
set_option Elab.async false

def phase (z : Bits) : State :=
  if z.1 then if z.2 then 3 else 4 else if z.2 then 0 else 2
def number (z : Bits) := z.1.toNat+2*z.2.toNat
def pulse : Op := ⟨5,6,16,5⟩
def preload (y : Row) := pulse.load (pulse.load y)
def midway (z : Bits) :=
  if z.1 then if z.2 then 56 else 16 else if z.2 then 116 else 26
def pair (x : Row) : Bits := (x (-310),x (-309))
def Open (x y : Row) := LeftEq (shift x (-310)) y ∧ x (-308)=true

theorem safe : pulse.Safe := by constructor <;> decide +kernel

def check (p : Op) (w v n m a : Nat) :=
  ∀ i : Fin (2^a), agree n
    (Rule30.Packet.evolve (join 1 p.width p.bits (join 1 w v i.val)) p.ticks) m=true

private theorem first (z : Bits) :
    check pulse 8 (Five.packet (encode (phase z))) 7 (midway z) 3 := by
  unfold check;cases z;decide +revert +kernel

private theorem second (z : Bits) :
    check pulse 7 (midway z) 3 (number z+4) 0 := by
  unfold check;cases z;decide +revert +kernel

variable {x y r : Row} {z : Bits} {h : Test} {n : Nat}

theorem preloadPins (a : Pins x n y) : Pins (preload x) (6+(6+n)) (preload y) :=
  Op.preserve safe (Op.preserve safe a)

theorem advance {o : Op} {i : Int} {w v n m a : Nat}
    (u : o.Safe) (l : LeftEq (shift x i) (o.load y)) (d : Has (shift x i) 0 w v)
    (c : check o w v n m a) (g : n+2*o.ticks≤o.width+(w+a)) :
    let t := shift (run x o.ticks) (i+o.ticks-o.width)
    LeftEq t y ∧ Has t 0 n m := by
  obtain ⟨f,b⟩ := Op.readied u l
  let p (j : Nat) := shift x i (0+↑w+j)
  let q := Plan.Packed.pack p a
  have extra : Has (shift x i) (0+↑w) a q := by
    intro j hj
    simp [q,p,pack_bit,hj]
  have data := d.append extra
  have cmd : Has (shift x i) (-↑o.width) o.width o.bits := f
  have w₀ : (-(o.width:Int)+↑o.width)=(0:Int) := by omega
  have row := cmd.append (by rw [w₀];exact data :
    Has (shift x i) (-(o.width:Int)+o.width) (w+a) (join 1 w v q))
  have known := (row.after o.ticks g).replace (Nat.le_refl n) (c ⟨q,pack_lt p a⟩)
  have move (k : Int) : run (shift x i) o.ticks k=run x o.ticks (k+i) := by
    rw [show shift x i=(fun j => x (j- -i)) by funext j;simp [shift],Recurrent.translate]
    simp
  constructor
  · intro j hj
    have t := b j hj
    rw [Op.turn,move] at t
    rw [shift,←t]
    congr 1;omega
  intro j hj
  rw [known j hj,move,shift]
  congr 1;omega

theorem reveal (a : Five.Held (shift x (-308)) (preload y) (encode (phase z))) :
    Open (run x 10) y ∧ pair (run x 10)=z := by
  obtain ⟨l,v⟩ := advance (y:=pulse.load y) safe a.base a.data (first z) (by decide)
  obtain ⟨g,t⟩ := advance safe l v (second z) (by decide)
  rw [←run_add] at g t
  have bits (z : Bits) :
      (number z+4).testBit 0=z.1 ∧ (number z+4).testBit 1=z.2 ∧ (number z+4).testBit 2=true :=
    by cases z;decide +revert +kernel
  have e := bits z
  exact ⟨⟨g,(t 2 (by decide)).symm.trans e.2.2⟩,
    Prod.ext ((t 0 (by decide)).symm.trans e.1) ((t 1 (by decide)).symm.trans e.2.1)⟩

theorem Open.data (l : Open x y) :
    Has (shift x (-310)) 0 3 (number (pair x)+4) := by
  have v (z : Bits) :
      (number z+4).testBit 0=z.1 ∧ (number z+4).testBit 1=z.2 ∧
      (number z+4).testBit 2=true := by cases z;decide +revert +kernel
  intro i hi
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact (v (pair x)).1
  · exact (v (pair x)).2.1
  exact (v (pair x)).2.2.trans l.2.symm

theorem Open.other (a : Open x y) (west : ∀ j< -310, r j=x j) (guard : r (-308)=true) :
    Open r y := ⟨fun j hj => (west (j+ -310) (by omega)).trans (a.1 j hj),guard⟩

theorem Open.common (a : Open x y) (b : Open r y) (j : Int) (l : j< -310) : x j=r j := by
  have u := (a.1 (j+310) (by omega)).trans (b.1 (j+310) (by omega)).symm
  rwa [shift,shift,show j+310+ -310=j by omega] at u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
