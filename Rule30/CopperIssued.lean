import Rule30.CopperFixed

/-! A scheduled sampler for any chosen nonempty cyclic tag read.
The special case of a first Siren write presupposes its index.
This is not a method for computing that index or detecting an
event at an unknown date. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Repetition
open CTS (Program)
open Pulse (Word)
open Plan (Target)
open Siren (after)

def Sampler (p : Program) (v : Word) (m : Nat) (b : Bool) (u : Word) :=
  let j := 3*m
  let s := device p j b u
  ∃ a, let T := lead p j a
       let x := fixed p j b u v T
       Queue.launch 0 v+a=Queue.launch j (b::u) ∧ s.Enabled p ∧
       Steps s p m a (s.deck 0 v) (installed p j b u) ∧
       s.q.after (s.deck 0 v) a=installed p j b u ∧
       s.Pop (installed p j b u) j (some b) (Queue.skip j b) ∧
       Lower x 0 5 ∧
       (∀ i, Queue.stop p-sensor p j T (T+1)<i → x i=false) ∧
       (Failed (run x) 0 ↔ b=true)

theorem sampler {p : Program} (v : Word) (m : Nat) (b : Bool) (u : Word)
    (e : (after (CTS.initial p v) m).tape=b::u) : Sampler p v m b u := by
  have w : (CTS.initial p v).phase=Queue.phase p 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  obtain ⟨a,z,f⟩ := route w (m:=m) (by rw [e];simp)
  rw [e,Nat.zero_add] at z f
  let s := device p (3*m) b u
  have g : s.Enabled p := ⟨rfl,rfl⟩
  exact ⟨a,z,g,f s g,(appointment p _ b u v _ z).1,
    s.symbol g.1 _ _ _,footprint p _ b u v _ z⟩

theorem issued (p : Target) (w : Word) (i : Nat)
    (h : Siren.First p (CTS.initial p.prog w) i) :
    let a := (Siren.target p).prog
    ∃ v, Sampler a (Siren.encode w) (4*i) true
        (false::false::false::Siren.encode v) ∧
        (after (Siren.start p w) (4*i+1)).tape=
          false::false::false::(Siren.encode v++Siren.flag) := by
  obtain ⟨v,_,f,_,e,_⟩ := Siren.generated p w i h
  refine ⟨v,sampler _ _ _ _ ?_,e⟩
  change (after (Siren.start p w) (4*i)).tape=_
  rw [f]
  rfl

end Rule30.Copper
