import Rule30.QueueVetoPin

/-!
Post-pop information loss on the Siren queue. Both reads have the
same true address and suffix. At both true deletion completions,
the whole moving future agrees. Even the marked command's starting
row occurs strictly inside the other genuine pop.
-/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)


open Ruler (frame)

def lead (r s : Nat) := (Queue.panel prog).P*2^(pin r s+1)

theorem waits (r s : Nat) :
    wait r s false=lead r s+wait r s true ∧
    0<lead r s ∧ lead r s<wait r s false := by
  have g : 0<(Queue.panel prog).P := (Queue.panel prog).e.positive _
  have a := Nat.mul_pos g (Nat.two_pow_pos (pin r s+1))
  have k := Nat.mul_pos g (Queue.positive (pin r s) true)
  have e : wait r s false=lead r s+wait r s true := by
    simp [wait,lead,Queue.skip,Nat.mul_add,Nat.add_comm]
  exact ⟨e,a,by rw [e];exact Nat.lt_add_of_pos_right k⟩

structure Clash (m r s d u v : Nat) : Prop where
  shadow : Copy m r s d
  quiet : Read r s false u
  loud : Read r s true v
  offset : d+v=u+lead r s
  aligned : d+(v+wait r s true)=u+wait r s false
  signal : Siren.Fired p (frame (movie r s false) (d+v))
  spurious : ∀ n, ¬Siren.At p (tape r s false) n (d+v)

theorem collision (m lo : Nat) (h : 0<m) :
    ∃ r s d u v, lo≤r ∧ r+s+1≤lo+m ∧ Clash m r s d u v := by
  obtain ⟨r,s,d,l,a,e,c⟩ := counterfeit m lo h
  obtain ⟨u,f⟩ := visits r s false
  obtain ⟨v,g⟩ := visits r s true
  have eq := (pop f).2.trans (pop g).2.symm
  rw [←e,Nat.add_assoc (age r s false) d] at eq
  have sync := (Nat.add_left_cancel eq).symm
  have fake : Siren.Fired p (frame (movie r s false) (d+v)) := by
    rw [c.2.2];exact lights g
  refine ⟨r,s,d,u,v,l,a,c,f,g,?_,sync,fake,?_⟩
  · rw [(waits r s).1,←Nat.add_assoc,←Nat.add_assoc] at sync
    exact Nat.add_right_cancel sync
  intro n k
  exact silent r s ((Siren.detectsGate p (tape r s false)).mpr ⟨n,d+v,k,fake⟩)

/-- Grant the reader the actual pop completion, input length, command
number, physical tap address, entire surviving tape, a clock residue,
and the entire moving future. This still does not determine the mark. -/
def test (m r s : Nat) (b : Bool) (t : Nat)
    (A : Nat → Nat → Nat → Word → Nat → (Nat → Row) → Prop) :=
  let z := t+wait r s b
  A (tape r s b).length (count r s) (pin r s) rest (z%m)
    (fun k => frame (movie r s b) (z+k))

theorem noRestart (m : Nat) (h : 0<m)
    (A : Nat → Nat → Nat → Word → Nat → (Nat → Row) → Prop) :
    ¬∀ r s b t, Read r s b t →
      (Halts next p.marked (start r s b) ↔ test m r s b t A) := by
  intro yes
  obtain ⟨r,s,d,u,v,_,_,c⟩ := collision m 0 h
  have good := (yes r s true v c.loud).mp ⟨_,(marked r s).1⟩
  apply silent r s
  apply (yes r s false u c.quiet).mpr
  simp only [test,length,←c.aligned,phase c.shadow,Nat.add_assoc d,c.shadow.2.2] at good ⊢
  exact good

end Rule30.QueueVeto
