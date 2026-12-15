import Rule30.TwoFiveClasses

/-!
Every robust Boolean response is achievable at a single physical site
in at most nine ticks. The left half-line can be loaded for an arbitrary
next command. The parts of the truth table are numbered x₀+2x₁+4x₂.
-/
namespace Rule30.Two.Feedback.Five.Classes
open Packet Routing Routing.Op Plan.Packed

abbrev Gate := Fin 24

def table : List (Nat × Op) :=
  [(0x00,⟨2,3,2,2⟩), (0x01,⟨9,12,749,9⟩), (0x10,⟨6,7,41,6⟩),
   (0x11,⟨2,3,1,2⟩), (0x44,⟨4,5,8,4⟩), (0x45,⟨6,8,60,5⟩),
   (0x46,⟨5,6,55,5⟩), (0x47,⟨5,6,35,4⟩), (0x54,⟨3,4,5,2⟩),
   (0x55,⟨2,4,1,2⟩), (0x56,⟨6,8,234,5⟩), (0x57,⟨3,4,8,2⟩),
   (0xa8,⟨2,2,2,2⟩), (0xa9,⟨6,8,235,5⟩), (0xaa,⟨2,4,0,2⟩),
   (0xab,⟨3,4,4,2⟩), (0xb8,⟨5,6,34,4⟩), (0xb9,⟨6,8,220,5⟩),
   (0xba,⟨6,8,61,5⟩), (0xbb,⟨5,7,35,4⟩), (0xee,⟨2,3,6,2⟩),
   (0xef,⟨7,9,167,6⟩), (0xfe,⟨9,12,3980,8⟩), (0xff,⟨2,3,5,2⟩)]

def item (g : Gate) := table[g.val]'(show g.val < 24 from g.isLt)
def op (g : Gate) := (item g).2
def mask (g : Gate) := (item g).1
def action (g : Gate) (u : Triple) := (mask g).testBit u.val

theorem limits (g : Gate) :
    2≤(op g).ticks ∧ (op g).ticks≤9 ∧ 1+2*(op g).ticks≤(op g).width+(3+4) := by
  decide +revert +kernel

theorem distinct (g h : Gate) : mask g=mask h → g=h := by decide +revert +kernel

set_option maxHeartbeats 5000000 in
theorem exact_set (m : Fin 256) :
    Legal (fun u => m.val.testBit u.val) ↔ ∃ g, mask g=m.val := by
  rw [← Classical.not_not (a:=∃ g, mask g=m.val),not_exists]
  unfold Legal
  decide +revert +kernel

theorem choose {f : Triple → Bool} (h : Legal f) : ∃ g, action g=f := by
  let m : Fin 256 := ⟨pack (fun i => f ⟨i%8,by omega⟩) 8,pack_lt _ _⟩
  have e : (fun u : Triple => m.val.testBit u.val)=f := by
    funext u
    unfold m
    rw [pack_bit,decide_eq_true u.isLt,Bool.true_and,Fin.ext (show (⟨u.val%8,by omega⟩:Triple).val=u.val from Nat.mod_eq_of_lt u.isLt)]
  obtain ⟨g,t⟩ := (exact_set m).mp (by rwa [e])
  exact ⟨g,by unfold action;rw [t];exact e⟩

private def valid (o : Op) :=
  decide (o.cut≤o.ticks ∧ o.width≤2*o.cut ∧
    ∀ a : Fin (2^o.extra), ∀ b : Fin (2^o.reach), o.guard a.val b.val=true)

set_option maxHeartbeats 8500000 in
theorem safe (g : Gate) : (op g).Safe := by
  have h : valid (op g)=true := by decide +revert +kernel
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  exact ⟨a,b,c⟩

set_option maxHeartbeats 4500000 in
private theorem checked (g : Gate) (u : Triple) (e : Fin 16) :
    (evolve (join 1 (op g).width (op g).bits (join 1 3 u.val e.val)) (op g).ticks).testBit 0=
      action g u := by decide +revert +kernel

theorem fire {x y : Row} {g : Gate} {u : Triple}
    (h : LeftEq x ((op g).load y)) (a : Has x 0 3 u.val) :
    LeftEq ((op g).turn x) y ∧ (op g).turn x 0=action g u := by
  obtain ⟨p,l⟩ := readied (safe g) h
  refine ⟨l,?_⟩
  let e : Fin 16 := ⟨pack (fun i => x (3+i)) 4,pack_lt _ _⟩
  have far : Has x (0+↑(3:Nat)) 4 e.val := by
    intro i hi
    simp [e,pack_bit,hi]
  have b : Has x (-(op g).width) ((op g).width+(3+4))
      (join 1 (op g).width (op g).bits (join 1 3 u.val e.val)) := by
    apply Has.append p
    rw [show -((op g).width:Int)+(op g).width=0 by omega]
    exact a.append far
  have d := b.after (op g).ticks (limits g).2.2
  rw [← checked g u e,d 0 (by decide),turn]
  congr 1
  omega

theorem robust (g : Gate) : Robust (action g) := by
  refine ⟨(op g).load (fun _ => false),fun y =>
    run y ((op g).ticks-2) (0+(op g).ticks-(op g).width),?_⟩
  intro x u h a
  have t := (limits g).1
  dsimp only
  rw [← run_add,show 2+((op g).ticks-2)=(op g).ticks by omega]
  exact (fire h a).2

theorem classification (f : Triple → Bool) : Robust f ↔ Legal f := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨g,rfl⟩ := choose h
  exact robust g

end Rule30.Two.Feedback.Five.Classes
