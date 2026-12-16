import Rule30.DrumPitchLogicIntakeForestWire

/-! Three simultaneous ternary address trees on one Rule 30 orbit.
They carry the two literal inputs and their parity. The ordinary
receive law includes all nine lamp samples of every slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Law (x : Row) (P : Nat) (a c : Bool) (i : Nat) :=
  Observed x i ∧
  (∀n,i=marks P n → Relay.input x i=front (value (mk c a) n) ∧
    Relay.phaseAt x i=rear (value (mk c a) n)) ∧
  (Relay.input x i=true ↔ (i=0 ∧ c=true) ∨ (i=2 ∧ a=true) ∨ (i=4 ∧ xor a c=true) ∨
    ∃j k,k<9 ∧ Relay.data x j k=true ∧ i=P+9*j+k) ∧
  ∀j t,chosen P j=true → i=P+9*j+Tree.outlet t → Carries x j t i

variable (P : Nat) (hp : 4≤P) (p : Delay.Schedule) (a c : Bool) (tail : Row)
include hp

theorem routed {i j : Nat} (t : Fin 3) (h : Through p P i) (b : chosen P j=true)
    (e : i=P+9*j+Tree.outlet t) : Carries (row p a c tail) j t i := by
  obtain ⟨n,rfl⟩ := (visits hp j).1 b
  rw [←childrenAt] at e
  subst i
  exact transfer p a c tail hp t h

theorem law (i : Nat) (h : Through p P i) : Law (row p a c tail) P a c i := by
  have seed (n : Fin 3) (e : i=marks P n.val) :
      Relay.input (row p a c tail) i=root a c n := by
    subst i
    exact (marked p a c tail hp h).1.trans (roots a c n)
  refine ⟨observed p a c tail i,?_,?_,fun _ t b e => routed P hp p a c tail t h b e⟩
  · intro n e
    subst i
    exact marked p a c tail hp h
  constructor
  · intro b
    obtain ⟨n,t⟩ := boundary p a c tail hp h b
    obtain _ | _ | _ | n := n
    · exact Or.inl ⟨t.symm.trans (start P).1,(seed 0 t.symm).symm.trans b⟩
    · exact Or.inr (Or.inl ⟨t.symm.trans (start P).2.1,(seed 1 t.symm).symm.trans b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t.symm.trans (start P).2.2,(seed 2 t.symm).symm.trans b⟩))
    let k : Fin 3 := ⟨n%3,by omega⟩
    have e : i=P+9*marks P (n/3)+Tree.outlet k := by
      rw [←childrenAt,child,show 3*(n/3)+3+k.val=n+3 by change 3*(n/3)+3+n%3=n+3;omega]
      exact t.symm
    have z := routed P hp p a c tail k h (arrive hp (n/3)) e
    exact Or.inr (Or.inr (Or.inr ⟨marks P (n/3),Tree.outlet k,by unfold Tree.outlet;omega,
      z.1.trans b,e⟩))
  rintro (⟨e,b⟩ | ⟨e,b⟩ | ⟨e,b⟩ | ⟨j,k,l,s,e⟩)
  · exact (seed 0 (e.trans (start P).1.symm)).trans b
  · exact (seed 1 (e.trans (start P).2.1.symm)).trans b
  · exact (seed 2 (e.trans (start P).2.2.symm)).trans b
  have v := s
  rw [((observed p a c tail j).2.2 k l).1,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨n,t⟩ := boundary p a c tail hp (h.prefix (by omega)) v.1
  have z : chosen P j=true := (visits hp j).2 ⟨n,t⟩
  let r : Fin 3 := ⟨k/3,by omega⟩
  have y : Tree.outlet r=k := by change 2+3*(k/3)=k;omega
  have w := routed P hp p a c tail r h z (by rw [y];exact e)
  rw [←y] at s
  exact w.1.symm.trans s

theorem literal :
    ∃x : Row,(∀i,2533≤i → x i=tail i) ∧
      ∀a c,let y := EdgeTrain.put (EdgeTrain.put x 15 a) 54 c
        ∀i,Law y P a c i := by
  let p := schedule P hp
  refine ⟨row p false false tail,(source p).exterior false false tail,?_⟩
  intro a c
  dsimp only
  rw [put]
  exact fun i => law P hp p a c tail i (fun _ _ => rfl)

theorem finite (N : Nat) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,2533≤i → x i=tail i) ∧
      ∀a c,let y := EdgeTrain.put (EdgeTrain.put x 15 a) 54 c
        ∀i,i≤N → Law y P a c i := by
  let p := capped P N hp
  have dark : ∀i,N+1≤i → p.live i=false := by
    intro i l
    simp [p,capped,show ¬i≤N by omega]
  refine ⟨row p false false tail,periodic p false false tail (N+1) dark,
    (source p).exterior false false tail,?_⟩
  intro a c
  dsimp only
  rw [put]
  exact fun i h => law P hp p a c tail i ((cap_agrees P N hp).prefix h)

theorem layer {x : Row} (h : ∀i,Law x P a c i) (n : Nat) :
    (∀r,∀t : Fin (3^n),Relay.input x (marks P (node r n t.val))=root a c r) ∧
    ∀r s,∀t u : Fin (3^n),marks P (node r n t.val)=marks P (node s n u.val) → r=s ∧ t=u := by
  constructor
  · intro r t
    exact ((h _).2.1 _ rfl).1.trans (copies a c r n t.val)
  intro r s t u z
  have e : node r n t.val=node s n u.val := by
    by_cases b : node r n t.val<node s n u.val
    · have := order hp b;omega
    by_cases d : node s n u.val<node r n t.val
    · have := order hp d;omega
    omega
  have f := distinct n t.isLt u.isLt e
  exact ⟨f.1,Fin.ext f.2⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
