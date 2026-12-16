import Rule30.CompassSirenRetrySweep

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Retry

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch)

variable {p : Target} {w : Word}

theorem advance {m N : Nat} (a : AtFront p w m N) {k : Nat} (l : k≤N) :
    AtFront p w (m+4*k) (N-k) := by
  obtain ⟨j,u,h⟩ := a
  have v : train N=train k++train (N-k) := by
    rw [train,train,train,List.replicate_append_replicate,Nat.add_sub_of_le l]
  rw [v,List.append_assoc] at h
  refine ⟨j+k,u++train (2*k),?_⟩
  rw [add _ m,h,expand,List.append_assoc]

theorem shift {b u N k : Nat} (d : b%455=(2484*N+u+2484*k)%455) (s m : Nat) :
    (s*2^(3*(m+4*k))*(b+12))%455=
      (s*2^(3*m)*(2484*N+u+12+2484*k))%455 := by
  have f : (s*2^(3*(m+4*k)))%455=(s*2^(3*m))%455 := by
    rw [show 3*(m+4*k)=3*m+12*k by omega,Nat.mul_mod,wrap,←Nat.mul_mod]
  have a : (b+12)%455=(2484*N+u+12+2484*k)%455 := by omega
  rw [Nat.mul_mod,f,a,←Nat.mul_mod]

theorem emission {m N j k : Nat} {u : Tape}
    (a : after (start p w) m=packet p j (train N++u)) (l : k<N) :
    ∃ t≥m+4*k, Offer p w (m+4*k) t ∧
    (scale p*launch 0 (encode w)+t)%455=
      (scale p*2^(3*m)*(2484*N+body (render u)+12+2484*k))%455 := by
  have h : after (start p w) (m+4*k)=
      packet p (j+k) ((train (N-k)++u)++train (2*k)) := by
    have v : train N=train k++train (N-k) := by
      rw [train,train,train,List.replicate_append_replicate,Nat.add_sub_of_le (Nat.le_of_lt l)]
    rw [add _ m,a,v,List.append_assoc,expand]
  have d := mass N k u (Nat.le_of_lt l)
  rw [show N-k=N-k-1+1 by omega,more,List.cons_append,List.cons_append] at h d
  obtain ⟨t,b,c,e⟩ := transmit h
  refine ⟨t,b,c,?_⟩
  rw [e]
  exact shift d (scale p) m

/-- Any complete block of 455 consecutive copies within a train
contains an authenticated physical offer at each requested phase. -/
theorem sweep {m N : Nat} (a : AtFront p w m N) (l : 455≤N) (r : Nat) :
    ∃ k<455, ∃ t≥m+4*k, Offer p w (m+4*k) t ∧ t%455=r%455 := by
  obtain ⟨j,u,g⟩ := a
  obtain ⟨e,d⟩ := dyadic p
  obtain ⟨k,b,f⟩ := solve (e+3*m) (2484*N+body (render u)+12)
    (scale p*launch 0 (encode w)+r)
  rw [Nat.pow_add,←d] at f
  obtain ⟨t,y,c,z⟩ := emission g (by omega : k<N)
  rw [f] at z
  exact ⟨k,b,t,y,c,by omega⟩

/-- No bound on the length of a silent prefix or on the number of
consecutive complete copies that can be skipped at the front. -/
theorem retries (h : Halts next p.marked (initial p.prog w)) (floor skip : Nat) :
    ∃ m≥floor, ∀ n≤skip, ∀ r, ∃ k<455, ∃ t≥m+4*(n+k),
      Offer p w (m+4*(n+k)) t ∧ t%455=r%455 := by
  let depth := floor+skip+455
  obtain ⟨m,v,f⟩ := growth p w h depth
  have g : floor+skip+455<2^depth := Nat.lt_two_pow_self
  refine ⟨m,by dsimp [depth] at v;omega,?_⟩
  intro n b r
  obtain ⟨k,l,t,y,c,e⟩ := sweep (advance f (by omega : n≤2^depth)) (by omega) r
  refine ⟨k,l,t,by omega,?_,e⟩
  rw [show m+4*(n+k)=m+4*n+4*k by omega]
  exact c

theorem criterion (p : Target) (w : Word) (r : Nat) :
    Halts next p.marked (initial p.prog w) ↔
    ∀ floor, ∃ m, ∃ t≥floor, Offer p w m t ∧ t%455=r%455 := by
  constructor
  · intro h floor
    obtain ⟨m,a,b⟩ := retries h floor 0
    obtain ⟨k,_,t,y,c,e⟩ := b 0 (by decide) r
    exact ⟨_,t,by omega,c,e⟩
  intro h
  obtain ⟨_,_,_,c,_⟩ := h 0
  exact honest c

end Rule30.Rotor.Front.Pair.Compass.Siren.Retry
