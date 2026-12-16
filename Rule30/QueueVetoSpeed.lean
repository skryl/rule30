import Rule30.QueueVetoDelay

/-! A sharp lower bound and phase constraint on the time of first
arrival at arbitrarily many stations, allowing any eastern half-row. -/
namespace Rule30.QueueVeto.Speed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Contact
variable {x : Row} {b : Int} {a t u : Nat}

theorem station (h : Lower x b a) (n : Nat) : Lower x (b-41*↑n) (a+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega]
    exact ih.west

theorem earliest (h : Lower x b a) (g : First x (b-41) u) : ∃ v, First x b v := by
  by_cases l : ∃ i<u, hit (run x i) b
  · obtain ⟨i,v,r⟩ := l
    clear g v
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases l : ∃ j<i, hit (run x j) b
      · obtain ⟨j,k,r⟩ := l
        exact ih j k r
      exact ⟨i,r,fun j k f => l ⟨j,k,f⟩⟩
  exact False.elim ((intact (t:=u) h (fun j k f => l ⟨j,k,f⟩) u (by omega)).behind g.1)

theorem series (h : Lower x b a) (f : First x b t) (n : Nat)
    (g : First x (b-41*↑(n+1:Nat)) u) :
    ∃ k, u=t+lagAt x b a t+115+129*n+13*k := by
  induction n generalizing u with
  | zero =>
    have r : First x (b-41) u := by simpa using g
    simpa using link h f r
  | succ n ih =>
    rw [show b-41*↑(n+1+1:Nat)=b-41*↑(n+1:Nat)-41 by omega] at g
    have l := station h (n+1)
    obtain ⟨v,r⟩ := earliest l g
    obtain ⟨k,p⟩ := ih r
    obtain ⟨m,q⟩ := link l r g
    have z := (Ancestry.synchronizes l r (by omega)).1
    rw [lagAt,z,show ∀ j, delay 11 j=14 from fun _ => rfl] at q
    exact ⟨k+m,by omega⟩

theorem bound (h : Lower x b a) (f : First x b t) (n : Nat)
    (g : First x (b-41*↑(n+1:Nat)) u) : t+127+129*n≤u := by
  obtain ⟨k,r⟩ := series h f n g
  have m : 12≤lagAt x b a t := (lag ..).1
  omega

theorem aligned (h : Lower x b a) (f : First x b t) (n : Nat)
    (g : First x (b-41*↑n) u) (l : (a+t)%13=11) : ∃ k, u=t+129*n+13*k := by
  cases n with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at g
    have z : u=t := Nat.le_antisymm (Nat.le_of_not_lt (fun e => g.2 _ e f.1))
      (Nat.le_of_not_lt (fun e => f.2 _ e g.1))
    exact ⟨0,by omega⟩
  | succ n =>
    obtain ⟨k,r⟩ := series h f n g
    rw [lagAt,l,show ∀ j, delay 11 j=14 from fun _ => rfl] at r
    exact ⟨k,by omega⟩

theorem delayed (h : Lower x b a) (f : First x b t) (n : Nat)
    (g : First x (b-41*↑n) u) (l : 16≤t) : ∃ k, u=t+129*n+13*k :=
  aligned h f n g (Ancestry.synchronizes h f l).1

/-- One fixed finite launch attains the aligned bound at every station. -/
theorem sharp (b : Int) : Lower (lay b 11 0xadb) b 11 ∧
    ∀ n : Nat, First (lay b 11 0xadb) (b-41*↑n) (129*n) := by
  have p : Pulse (lay b 11 0xadb) b := ⟨lower _ _ _,fun i _ => (upper ..).symm⟩
  exact ⟨p.1,fun n => (p.arrival n).1⟩

end Rule30.QueueVeto.Speed
