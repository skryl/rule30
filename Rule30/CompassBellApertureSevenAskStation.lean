import Rule30.CompassBellApertureSevenAskScanner

namespace Rule30.Watched.Control.Seven.Edge.Ask
open Well (scanner)

def Schedule (w : List Bool) (h r : Nat → Nat) :=
  h 0=0 ∧ (∀ t,Frame w t (h t)) ∧ ∀ t,Span w t (h t) (h (t+1)) (r t)

theorem everyTick (w : List Bool) : ∃ h r,Schedule w h r := by
  let state (t : Nat) := {i // Frame w t i}
  let start : state 0 := ⟨0,origin w⟩
  have f (t : Nat) (a : state t) : ∃ z : state (t+1),∃ r,Span w t a.val z.val r := by
    obtain ⟨j,r,e⟩ := scan w a.property
    exact ⟨⟨j,e.2.2.1⟩,r,e⟩
  let path := Nat.rec (motive:=state) start (fun t a => Classical.choose (f t a))
  have g (t : Nat) : ∃ r,Span w t (path t).val (path (t+1)).val r :=
    Classical.choose_spec (f t (path t))
  exact ⟨fun t => (path t).val,fun t => Classical.choose (g t),
    congrArg (fun y : state 0 => y.val) (show path 0=start by rfl),fun t => (path t).property,
    fun t => Classical.choose_spec (g t)⟩

variable {w : List Bool} {h r : Nat → Nat}

theorem Schedule.order (s : Schedule w h r) (t u : Nat) (l : t≤u) : h t≤h u := by
  induction l with
  | refl => omega
  | @step i l ih =>
    have a := (s.2.2 i).1
    have b := (s.2.2 i).2.1
    exact Nat.le_trans ih (Nat.le_trans a (Nat.le_of_lt b))

theorem Schedule.span (s : Schedule w h r) (i : Nat) :
    ∃ t,h t≤i ∧ i<h (t+1) := by
  induction i with
  | zero =>
    obtain ⟨f,g,_⟩ := s.2.2 0
    exact ⟨0,by rw [s.1];omega,by omega⟩
  | succ i ih =>
    obtain ⟨t,f,g⟩ := ih
    by_cases u : i+1<h (t+1)
    · exact ⟨t,by omega,u⟩
    obtain ⟨q,v,_⟩ := s.2.2 (t+1)
    exact ⟨t+1,by omega,by omega⟩

theorem Schedule.marks (s : Schedule w h r) (i : Nat) :
    (scanner machine).Mark (trace w i) ↔
      ∃ k,i=r (45*k+12) ∧ report (head w) w.tail k=true := by
  constructor
  · intro l
    obtain ⟨t,a,b⟩ := s.span i
    obtain ⟨e,p⟩ := ((s.2.2 t).2.2.2.2 i a b).mp l
    obtain ⟨k,z,v⟩ := (stationary w (t+1)).mp p
    exact ⟨k,by rw [e,show t=45*k+12 by omega],v⟩
  rintro ⟨k,rfl,v⟩
  obtain ⟨l,z,_,_,d⟩ := s.2.2 (45*k+12)
  exact (d _ l z).mpr ⟨rfl,(stationary _ _).mpr ⟨k,rfl,v⟩⟩

def event (w : List Bool) (n : Nat) :=
  ∃ k,n=3*k ∧ report (head w) w.tail k=true

theorem probe (w : List Bool) (n : Nat) :
    physicalRow w (15*n+13) 3=true ↔ event w n := by
  have p := (boundary w (15*n+12)).2
  rw [and_iff_right (show (15*n+12)%15=12 by omega)] at p
  refine p.symm.trans ((stationary w _).trans ?_)
  exact exists_congr (fun k => and_congr (by omega) Iff.rfl)

theorem station (w : List Bool) :
    ∃ h j : Nat → Nat,h 0=0 ∧ (∀ t, Frame w t (h t)) ∧
      (∀ n,h (15*n+12)≤j n ∧ j n<h (15*n+13) ∧
        Ticket w (15*n+12) (h (15*n+12)) (j n) ∧
        ((trace w (j n)).phase.val=1 ↔ event w n)) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      (∀ i,(scanner machine).Mark (trace w i) ↔
        ∃ n,i=j (3*n) ∧ report (head w) w.tail n=true) ∧
      (∀ t,detector.fires (physicalRow w t) ↔
        ∃ n,t=15*n+13 ∧ (scanner machine).Mark (trace w (j n))) := by
  obtain ⟨h,r,s⟩ := everyTick w
  let j n := r (15*n+12)
  have l (n : Nat) : h (15*n+12)≤j n ∧ j n<h (15*n+13) ∧
      Ticket w (15*n+12) (h (15*n+12)) (j n) := by
    obtain ⟨x,y,_,a,_⟩ := s.2.2 (15*n+12)
    exact ⟨x,y,a (by omega)⟩
  have q (n : Nat) : (scanner machine).Mark (trace w (j n)) ↔ event w n :=
    (l n).2.2.2.2.2.1.mark.trans (probe w n)
  refine ⟨h,j,s.1,s.2.1,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨x,y,g⟩ := l n
    refine ⟨x,y,g,?_⟩
    rw [g.2.2.2.2,←probe]
    change (physicalRow w (15*n+13) 3).toNat=1 ↔ _
    cases physicalRow w (15*n+13) 3 <;> decide
  · intro n
    have a := (l n).2.1
    have b := s.order (15*n+13) (15*(n+1)+12) (by omega)
    have c := (l (n+1)).2.2.2.1
    have d : 2^(15*(n+1))≤2^(15*(n+1)+12) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro i
    rw [s.marks]
    exact exists_congr (fun k => by rw [show 45*k=15*(3*k) by omega])
  intro t
  rw [physicalRow,stationary]
  constructor
  · rintro ⟨k,u,p⟩
    exact ⟨3*k,by omega,(q _).mpr ⟨k,rfl,p⟩⟩
  rintro ⟨n,u,p⟩
  obtain ⟨k,v,e⟩ := (q n).mp p
  exact ⟨k,by omega,e⟩

end Rule30.Watched.Control.Seven.Edge.Ask
