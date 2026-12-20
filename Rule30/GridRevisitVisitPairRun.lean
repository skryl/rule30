import Rule30.GridRevisitVisitPairReference

/-!
The three command bits operate on a separate writable pair. In phase 3 the first data bit controls a carry into the second. Phase 7 uses the same first bit as an XOR control without changing it.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace PairRegister
open Ruler (frame)
open Three (Aligned western)

abbrev Data := Bool × Bool

def act (k : Nat) (v : Data) : Data :=
  let (b,c) := v
  match k%8 with
  | 0 | 2 => (b,c)
  | 1 => (!b,c)
  | 3 => (!b,c ^^ b)
  | 4 | 5 => (b,!c)
  | 6 => (!b,!c)
  | _ => (b,c ^^ b)

def pins (x : Row) : Data := (x (-38),x (-39))

theorem visible (y : Row) : pins y=(western y 38,western y 39) := rfl

structure State (x : Row) (k : Nat) (v : Data) : Prop where
  clock : Aligned x false k
  data : pins x=v

variable {x : Row} {u k a b : Nat} {v : Data} {c : Bool}

private theorem instruction (u : Nat) (c : Bool) :
    act u (low u,c ^^ high u)=(low (u+1),c ^^ high (u+1)) := by
  have f : ∀i : Fin 16, ∀d : Bool,
      act i (low i,d ^^ high i)=(low (i.val+1),d ^^ high (i.val+1)) := by
    decide +kernel
  simpa only [act,low,high,byte,Nat.mod_mod,show u%16%8=u%8 by omega,
    show (u%16+1)%16=(u+1)%16 by omega] using f ⟨u%16,by omega⟩ c

theorem choose (k : Nat) (b : Bool) : ∃u : Nat,u%8=k%8 ∧ low u=b := by
  by_cases e : low k=b
  · exact ⟨k,rfl,e⟩
  exact ⟨k+8,by omega,by rw [duplicate];cases b <;> cases g : low k <;> simp_all⟩

theorem transport (h : Three.East x 0)
    (f : ∀r<39,western x r=Dispatch.strip a 94064 r)
    (g : western x 39=(c ^^ Dispatch.strip a 94064 39)) (t : Nat) :
    (∀r<39,western (frame x t) r=Dispatch.strip a (94064+t) r) ∧
    western (frame x t) 39=(c ^^ Dispatch.strip a (94064+t) 39) := by
  induction t with
  | zero => rw [Ruler.origin];exact ⟨f,g⟩
  | succ t ih =>
    have w : Dispatch.wire (8+(0+t))=Dispatch.wire (94064+t) := by
      unfold Dispatch.wire;congr 1;omega
    rw [Three.western_next,(h.stays t).input,w,←Nat.add_assoc,Three.clockNext]
    refine ⟨fillLocal ih.1 _,?_⟩
    let y := western (frame x t)
    let z := Dispatch.strip a (94064+t)
    change (y 39 ^^ (y 38 || y 37))=(c ^^ (z 39 ^^ (z 38 || z 37)))
    rw [show y 39=(c ^^ z 39) from ih.2,show y 38=z 38 from ih.1 38 (by decide),
      show y 37=z 37 from ih.1 37 (by decide),Bool.xor_assoc]

theorem State.next (h : State x k v) : State (frame x 98304) (k+1) (act k v) := by
  obtain ⟨u,g,b⟩ := choose k v.1
  have p : western x 38=v.1 := congrArg Prod.fst h.data
  have q : western x 39=v.2 := congrArg Prod.snd h.data
  have z := loadPins u 0
  change Dispatch.strip (8192*u) 94064 38=low u ∧ Dispatch.strip (8192*u) 94064 39=high u at z
  let m := v.2 ^^ high u
  have a : ∀r<39,western x r=Dispatch.strip (8192*u) 94064 r := by
    intro r l
    by_cases d : r=38
    · rw [d,p,z.1,b]
    have w := Three.atStart u 0 r (by omega)
    rw [Nat.add_zero,←Three.modWord,g,Three.modWord] at w
    exact (h.clock.cells _ (by omega)).trans w.symm
  have d : western x 39=(m ^^ Dispatch.strip (8192*u) 94064 39) := by
    rw [q,z.2];simp [m]
  have e := transport h.clock.east a d 98304
  have f : pins (frame x 98304)=(low (u+1),m ^^ high (u+1)) := by
    have t := loadPins u 1
    rw [Nat.mul_one] at t
    rw [visible,e.1 38 (by decide),e.2,t.1,t.2]
  refine ⟨h.clock.returned,?_⟩
  have r : v=(low u,m ^^ high u) := by simp [b,m]
  rw [f,←instruction,show act k v=act u v by unfold act;rw [g]]
  exact congrArg (act u) r.symm

end PairRegister

end Rule30.Grid.Revisit.Visit
