import Rule30.TwoColumnMarker

/-!
A fixed location and a single pattern for any infinite sequence of
four-way conjunctions. Idle blocks are all high. An active block
contains four independent signals, separated by high ticks. Its only
possible adjacent low pair starts at offset ten.
-/
namespace Rule30.Two.Column

structure Trial where
  on : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving Repr, DecidableEq

def Trial.accept (u : Trial) := u.on && u.a && u.b && u.c && u.d

def Trial.bit (u : Trial) (j : Nat) :=
  if u.on then
    [false,true,u.a,true,u.b,true,u.c,true,u.d,true,false,false,true][j]?.getD true
  else true

def wire (u : Nat → Trial) (t : Nat) := (u (t/13)).bit (t%13)
def board (u : Nat → Trial) := row (wire u) (fun _ => false)

theorem read (u : Nat → Trial) (k j : Nat) (l : j<13) :
    run (board u) (13*k+j) 0=(u k).bit j := by
  rw [board,trace,wire,show (13*k+j)/13=k by omega,show (13*k+j)%13=j by omega]

private theorem lock (a : Trial) (i : Fin 12) :
    a.bit i.val=false → a.bit (i.val+1)=false → i.val=10 := by
  cases a
  decide +revert +kernel

private theorem final (a : Trial) : a.bit 12=true := by
  cases a
  decide +revert +kernel

private theorem test (a : Trial) :
    ((∀ i : Fin 9, a.bit (1+i.val)=true) ∧ a.bit 10=false ∧ a.bit 11=false) ↔
      a.accept=true := by
  cases a
  decide +revert +kernel

variable (u : Nat → Trial)

theorem sync {t : Nat} (g : detector.fires (run (board u) t)) : ∃ k, t=13*k+1 := by
  have e := (recognize _).mp g
  obtain ⟨_,p,q⟩ := e
  rw [← run_add] at p q
  let k := (t+9)/13
  let j := (t+9)%13
  have a : t+9=13*k+j := by unfold k j;omega
  have b : j<13 := by unfold j;omega
  rw [a,read _ _ _ b] at p
  have c : j<12 := by
    by_cases z : j=12
    · rw [z,final] at p;contradiction
    omega
  rw [show t+10=13*k+(j+1) by omega,read _ _ _ (by omega)] at q
  have l : j=10 := lock (u k) ⟨j,c⟩ p q
  exact ⟨k,by omega⟩

theorem testAt (k : Nat) :
    detector.fires (run (board u) (13*k+1)) ↔ (u k).accept=true := by
  rw [recognize,streak,← test]
  have v (i : Nat) (l : i≤10) :
      run (run (board u) (13*k+1)) i 0=(u k).bit (1+i) := by
    rw [← run_add,Nat.add_assoc,read _ _ _ (by omega)]
  rw [v 9 (by decide),v 10 (by decide)]
  apply and_congr _ Iff.rfl
  constructor
  · intro h i
    rw [← v _ (by omega)]
    exact h _ i.isLt
  intro h i l
  rw [v _ (by omega)]
  exact h ⟨i,l⟩

theorem allTicks (t : Nat) :
    detector.fires (run (board u) t) ↔ ∃ k, t=13*k+1 ∧ (u k).accept=true := by
  constructor
  · intro g
    obtain ⟨k,rfl⟩ := sync u g
    exact ⟨k,rfl,(testAt u k).mp g⟩
  rintro ⟨k,rfl,e⟩
  exact (testAt _ _).mpr e

theorem finitely_active {k : Nat} (g : ∀ i, k≤i → (u i).on=false) :
    board u=Stream.prescribe (bits (wire u) (13*k)) (fun _ => false) := by
  apply eventually_high
  intro t l
  rw [wire,Trial.bit,g _ (by omega)]
  rfl

end Rule30.Two.Column
