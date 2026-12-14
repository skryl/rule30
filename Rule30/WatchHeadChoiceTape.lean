import Rule30.WatchHeadChoiceRead
import Rule30.WatchHeadCarry

/-!
The updated record supplies the later control bit of a third
independent target. On the same orbit it determines where the
returning unbounded carry scan starts.
-/
namespace Rule30.HeadChoice
open Ruler (frame add)
open Quad.Compact (Suffix)
open HeadContact (Train probe write Reaches Stops)

variable {x : Row} {s : State}

def command (s : State) :=
  if s.a then s.y && (s.z ^^ s.w) else s.y || (s.z ^^ s.w)

private theorem table (s : State) (v : Bool) :
    (Packet.evolve (Plan.Packed.join 1 1 v.toNat (packed .store s)) 32).testBit 0=
      (v ^^ command s) := by
  obtain ⟨a,b,c,d⟩ := s
  decide +revert +kernel

/-- A third independent target is the next ray to the left. Its
write depends on the records and on the accumulated result. -/
theorem Ready.next (h : Ready .store s x) :
    frame x 32 (-10)=(x (-10) ^^ command s) := by
  have q : Packet.Has x (-10) 1 (x (-10)).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    cases x (-10) <;> rfl
  have e : Suffix x (-10+↑(1:Nat)) (packed .store s) := h
  have a := (e.prepend q).after 32 0
  rw [table,Int.natCast_zero,Int.add_zero] at a
  exact a.symm

/-- At this entry the newly written Y bit unconditionally supplies
the next operation on the independent target, for either old Z. -/
theorem third {y z : Bool} (h : Ready .store ⟨true,y,z,false⟩ x) :
    let r := frame x 32
    r (-7)=(!y) ∧ r (-8)=z ∧
    frame x 64 (-9)=(r (-9) ^^ r (-7)) ∧
    frame x 64 (-10)=(r (-10) ^^ r (-7)) := by
  have u := h.step.fields
  simp [ticks,advance] at u
  dsimp only
  refine ⟨u.2.1,u.2.2.1,?_,?_⟩
  · have k := (stored h).2
    rw [show x (-6)=true from h.fields.1] at k
    exact k
  have q := h.step.next
  rw [←add] at q
  rw [u.2.1]
  cases y <;> cases z <;> exact q

/-- A single replacement check at the intermediate tick.
The target is controlled by the supplied value of the updated cell. -/
theorem third_copy {y z : Bool} (h : Ready .store ⟨true,y,z,false⟩ x) (v : Bool) :
    let r := frame x 32
    frame (put r (-7) v) 32 (-10)=(r (-10) ^^ v) := by
  cases z <;> cases v <;> exact (h.step.y _).next

/-- Two sweeps before every positive launch the state is
(1,!b,0,0). The first sweep writes b, the second reads it. -/
def launch (b : Bool) : State := ⟨true,b,true,b⟩

def source (b : Bool) : Int := if b then -9 else -8

def train (b : Bool) : Train where
  seed := row .store (launch b)
  site := source b
  period := 128
  active := by decide
  start := by
    constructor
    · cases b <;> decide +kernel
    intro j hj
    by_cases e : j< -9
    · rw [row,if_pos e]
    cases b
    · change j< -8 at hj
      rw [show j= -9 by omega]
      decide +kernel
    change j< -9 at hj
    omega
  ready := by
    intro i hi
    have k : -9≤i := by unfold source at hi;split at hi <;> omega
    let h := loaded .store (launch b)
    have q := (h.reset (i+9).toNat).symm.trans (h (i+9).toNat)
    rw [show -9+↑(i+9).toNat=i by omega] at q
    exact q

theorem stage (b : Bool) (n : Nat) :
    let v := (train b).phase n
    let r := frame v 64
    let t := frame v 96
    let z := (train b).phase (n+1)
    Ready .store ⟨true,!b,false,false⟩ r ∧
    Ready .store ⟨false,b,false,false⟩ t ∧
    Ready .store (launch b) z ∧
    z (-9)=t (-7) ∧ z (-10)=(t (-10) ^^ t (-7)) ∧
    (train b).site=(if z (-9) then -9 else -8) := by
  have h (k : Nat) : Ready .store (launch b) ((train b).phase k) := by
    induction k with
    | zero => rw [HeadContact.Train.zero];exact loaded _ _
    | succ k ih =>
      rw [HeadContact.Train.phase_add,Nat.mul_one]
      exact ih.reset
  let v := (train b).phase n
  have p : Ready .store ⟨true,!b,false,false⟩ (frame v 64) := by
    have q := (h n).forever 2
    cases b <;> exact q
  have s : Ready .store ⟨false,b,false,false⟩ (frame v 96) := by
    have q := (h n).forever 3
    cases b <;> exact q
  have q := h (n+1)
  dsimp only
  refine ⟨p,s,q,?_,?_,?_⟩
  · rw [q.fields.2.2.2,s.fields.2.1];rfl
  · rw [HeadContact.Train.phase_add,Nat.mul_one]
    have k := (third p).2.2.2
    rw [←add,←add] at k
    exact k
  rw [q.fields.2.2.2];rfl

/-- On either program an unbounded number of physical addresses
are visited. Every selected crossing writes the complement that
will be read at the next visit to that address. -/
theorem scan (b : Bool) (i m : Nat) :
    let e := train b
    let n := 2^i*(m+1)
    let x := e.phase n
    let d := e.distance i
    i<d ∧ Reaches x (if x (-9) then -9 else -8) d ∧
    probe (e.phase (n+2^i)) e.site d=write x e.site d ∧
    write x e.site d=(!probe x e.site d) := by
  have h := (train b).armed i (m+1)
  have a := h.cycle
  dsimp only
  rw [HeadContact.Train.phase_add _ (2^i*(m+1)) (2^i)]
  refine ⟨((train b).bounds _).1,?_,a.2⟩
  have k := Nat.mul_pos (Nat.two_pow_pos i) (Nat.succ_pos m)
  change 0<2^i*(m+1) at k
  obtain ⟨n,p⟩ : ∃ n, 2^i*(m+1)=n+1 := ⟨2^i*(m+1)-1,by omega⟩
  have u := (stage b n).2.2.2.2.2
  rw [←p] at u
  rw [←u]
  exact h.reaches

end Rule30.HeadChoice
