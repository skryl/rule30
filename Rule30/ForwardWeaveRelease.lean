import Rule30.ForwardWeaveBoot

/-!
The terminal relay marks the first renewed arrival and then every fourth
arrival. Exactly the westbound messages carrying that live tag reach the
stream stage. All interleaved messages are inactive west of the terminal.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

variable {p : Program} {w u : Word} {r : Port p w} {c d : Post p w}
  {s i n l : Nat}

def release (c : Post p w) (s : Nat) := ∃ n, c.time n=s ∧ n%4=1

theorem everyFourth (g : c.Gate d 1) (a : d.rank=c.rank+2) (k : Nat) :
    c.time (4*k+1)=d.time k := by
  rw [d.date,←g.contact,c.date 1,c.date (4*k+1),a,Nat.pow_add,show 2^2=4 from rfl,
    Nat.mul_one,Nat.mul_succ (2^c.rank),Nat.mul_assoc]
  omega

theorem release_iff (h : Begin p w d.rank (d.time 0)) (g : c.Gate d 1)
    (a : d.rank=c.rank+2) :
    release c s ↔ 0<s ∧ 2^d.rank ∣ launch 0 w+s := by
  constructor
  · rintro ⟨n,rfl,e⟩
    rw [show n=4*(n/4)+1 by omega,everyFourth g a]
    exact ⟨d.present _,ForwardWave.arrives.mp (d.reached _)⟩
  rintro ⟨_,b⟩
  have y : arrive p w d.rank s := ForwardWave.arrives.mpr b
  have t : d.time 0≤s := by
    by_cases z : s<d.time 0
    · exact False.elim (h.fresh z y)
    omega
  obtain ⟨k,rfl⟩ := d.full t y
  exact ⟨_,everyFourth g a k,by omega⟩

theorem Ready.live (h : Ready l r u) :
    ∃ c : Post p w, l=station p c.rank ∧
      ∀ s i, (∃ x, Flow l r s i x) ↔ release c s ∧ l<i ∧
        ForwardWave.enabled (flags p w s) (ForwardWave.first p) i=true := by
  obtain ⟨c,v,g,a⟩ := h.sender
  exact ⟨c,v,fun _ _ => by
    rw [coverage h.start h.bound h.west,release_iff h.start.pure g a,and_assoc]⟩

end Rule30.ForwardWeave
