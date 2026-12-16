import Rule30.TrackPairReadFirst

/-! At most one cell at each fixed strobe. Accept when the two
most recent high readings have residues 0 and 2 modulo 3.
An intervening high of any kind invalidates that pair. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def alarm (f : Nat → Bool) (t : Nat) :=
  t%3=2 ∧ f t=true ∧ ∃s,s<t ∧ s%3=0 ∧ f s=true ∧ ∀u,s<u → u<t → f u=false

variable {p : CTS.Program} {z : Word} {w : Word} {i t : Nat}

theorem zero (p : CTS.Program) (z : Word) : beginAt p z%3=0 := Nat.mul_mod_left _ _

theorem process (g : wins p ((Queue.code p).row w) z i) :
    alarm (signal p ((Queue.code p).row w)) (day p z i true) := by
  obtain ⟨l,u,v,b⟩ := g
  refine ⟨signs _ _ true,(sample w l true).trans u,beginAt p z,later l.2 _ _,zero p z,
    marker p w z,?_⟩
  intro t d e
  by_cases h : signal p ((Queue.code p).row w) t=true
  · rcases (high p w t).mp h with ⟨y,rfl⟩|⟨y,j,a,r,rfl,s⟩
    · exact False.elim (noMarker l d e)
    obtain ⟨rfl,f⟩ := prior l r d e
    rcases f with f|⟨rfl,rfl⟩
    · rw [b j f a] at s;contradiction
    rw [v] at s
    contradiction
  simpa using h

theorem recover (h : alarm (signal p ((Queue.code p).row w)) t) :
    ∃z i,wins p ((Queue.code p).row w) z i ∧ t=day p z i true := by
  obtain ⟨m,g,s,d,b,y,c⟩ := h
  rcases (high p w t).mp g with ⟨z,rfl⟩|⟨z,i,a,l,rfl,x⟩
  · have := zero p z;omega
  rcases (high p w s).mp y with ⟨v,rfl⟩|⟨v,j,r,_,rfl,_⟩
  · have u : day p z i a%3=if a then 2 else 1 := signs _ _ _
    obtain rfl : a=true := by cases a <;> simp_all
    have e : beginAt p v=beginAt p z := by
      by_cases k : beginAt p v<beginAt p z
      · have q := c _ k (later l.2 _ _)
        rw [marker] at q
        contradiction
      by_cases r : beginAt p z<beginAt p v
      · exact False.elim (noMarker l r d)
      omega
    rw [e] at c
    refine ⟨z,i,⟨l,x,?_,?_⟩,rfl⟩
    · exact (sample w l false).symm.trans (c _ (later l.2 _ _) (times l.2 i).2.1)
    intro j k a
    have f : live p z j := ⟨Nat.lt_trans k l.1,l.2⟩
    exact (sample w f a).symm.trans (c _ (later l.2 _ _) (old l.2 a k))
  have u : day p v j r%3=if r then 2 else 1 := signs _ _ _
  split at u <;> omega

theorem revisit (p : CTS.Program) (h : Word) (n : Nat) :
    ∃z,proposal z=h ∧ n<beginAt p z := by
  let z := List.replicate n false ++ true::h
  have u : n<z.length := by simp [z]
  have l := (room (panel p) z).2.2
  have d : 3*z.length<2^(3*z.length) := Nat.lt_two_pow_self
  unfold width scale height at l
  rw [Nat.mul_assoc 16,Nat.add_mul,Nat.one_mul] at l
  have e : base (panel p) z<4^(base (panel p) z) := Nat.lt_pow_self (by decide)
  exact ⟨z,returns h n,by unfold beginAt start;omega⟩

theorem exactAt (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ alarm (signal p ((Queue.code p).row w)) t) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←result]
  constructor
  · rintro ⟨t,_,a⟩
    obtain ⟨z,i,g,_⟩ := recover a
    exact ⟨proposal z,(succeeds _ _ _).mpr ⟨i,g⟩⟩
  rintro ⟨h,a⟩
  obtain ⟨z,rfl,g⟩ := revisit p h cut
  obtain ⟨i,v⟩ := (succeeds p _ z).mp a
  exact ⟨_,Nat.lt_trans g (later v.1.2 i true),process v⟩

end Rule30.TrackPairRead.Serial
