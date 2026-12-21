import Rule30.BobbinLogicTailPrimeEpochCyclePacket

/-!
A single phase bit and a free raw operand control a third command.
The first command computes A' = A XOR c while inverting Y independently
of both inputs. The actual generated register then controls a write,
giving Y''' = NOT Y XOR (A AND c). No blank gap is required.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r k i : Nat}

theorem held (h : Drive x r 1 (k+1)) :
    ∃i<2^(k+1), choose x r i=false := by
  obtain ⟨i,l,a⟩ := (changing h).switch
  change choose x r i≠choose x r (i+2^k) at a
  rw [Nat.pow_succ]
  cases e : choose x r i with
  | false => exact ⟨i,by omega,e⟩
  | true =>
    refine ⟨i+2^k,by omega,?_⟩
    exact (show ∀a b : Bool,a≠b → a=true → b=false by decide) _ _ a e

theorem stable (h : choose x r i=false) :
    b x r i=false ∧ a x r (i+1)=a x r i := by
  constructor
  · cases e : b x r i with
    | false => rfl
    | true => rw [legal _ _ _ e] at h;contradiction
  exact (show ∀a b : Bool,(a ^^ b)=false → b=a by decide) _ _ h

theorem Returns.update (h : Returns x r (2^(k+1))) (i : Nat) (s : Tape) (j : Nat) :
    let d := register x r k i s
    (d (j+2)).2.2=((d j).2.2 ^^ (((d j).1==(d j).2.1) && choose x r (i+j))) := by
  have u := h.handoff i s j
  dsimp only at *
  rw [h.run i s j] at u
  simpa only [command,op,(show ∀a b : Bool,(a ^^ (a ^^ b))=b by decide)] using u

def output (x : Row) (r k i : Nat) (s : Tape) (c : Bool) : Prop :=
  let d := register x (r+1) k i s
  d 1=(s 0 ^^ c,!(s 0 || c),!s 2) ∧
  (d 3).2.2=((!s 2) ^^ (s 0 && c))

theorem product (h : Returns x (r+1) (2^(k+1))) (l : choose x r i=false)
    (s : Tape) (e : s 1=true) : output x r k i s (a x r i) := by
  have q := stable l
  have f : b x (r+1) i=a x r i := by
    rw [b,a,show -↑(r+1:Nat)+1= -↑r by omega]
  have u : register x (r+1) k i s 1=(s 0 ^^ a x r i,!(s 0 || a x r i),!s 2) := by
    rw [show 1=0+1 by rfl,h.run,start,Nat.add_zero i,command,wire,q.1,
      Bool.or_false,f,e,op]
    simp
  refine ⟨u,?_⟩
  have v := h.update i s 1
  dsimp only at v
  rw [u,wire,q.2] at v
  simpa only [(show ∀u c d : Bool,
    (((u ^^ c)==(!(u || c))) && (c || d))=(u && c) by decide)] using v

/-- One phase pair, differing at a single site, works for all
inputs and for the same initial operand and remaining payload. -/
theorem gate (h : Drive x r 1 (k+1)) :
    ∃i<2^(k+1), ∃c : Bool, ∀s : Tape, s 1=true →
      let j := i+2^(k+1)
      let u := seed x (r+1) i s
      let v := seed x (r+1) j s
      u (-↑r)=c ∧ v (-↑r)=(!c) ∧ (∀z, z≠ -↑r → u z=v z) ∧
      output x r (k+1) i s c ∧ output x r (k+1) j s (!c) := by
  obtain ⟨i,l,h0⟩ := held h
  have h1 : choose x r (i+2^(k+1))=false := ((changing h).repeats i).trans h0
  have q : a x r (i+2^(k+1))=(!a x r i) :=
    (show ∀u v : Bool,u≠v → u=(!v) by decide) _ _ (changing h i)
  refine ⟨i,l,a x r i,fun s e => ?_⟩
  dsimp only
  rw [packed,packed]
  refine ⟨?_,?_,(h.switch i s).2,product (caller h) h0 s e,?_⟩
  · rw [header _ _ _ _ _ _ (by omega),Nat.one_mul];rfl
  · rw [header _ _ _ _ _ _ (by omega),Nat.one_mul];exact q
  rw [←q]
  exact product (caller h) h1 s e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
