import Rule30.CanalBallotScreenRead

/-! Even the full positive cyclic-tag reading needs only the shrinking
protected strip, including on the final unbounded-length journey. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def arrival (n : Nat) := 221+1677*n

variable {x : Row} {y : Nat → Row} {n i k : Nat}

theorem steady (p : Protected y (post n)) (f : Corridor y (post n) 221) :
    Keep y 0 (arrival n) 0 := by
  intro i l j r
  unfold arrival at l
  unfold post at *
  by_cases h : i<63
  · exact p.1 i h _ (by omega)
  by_cases u : i<86
  · have q := p.2.1 (i-63) (by omega) j (by omega)
    rw [Nat.add_sub_of_le (by omega : 63≤i)] at q
    simpa only [Nat.zero_add] using q
  by_cases w : i<120
  · have q := p.2.2.1 (i-86) (by omega) j (by omega)
    rw [Nat.add_sub_of_le (by omega : 86≤i)] at q
    simpa only [Nat.zero_add] using q
  by_cases m : i<221
  · have q := p.2.2.2 (i-120) (by omega) j (by omega)
    rw [Nat.add_sub_of_le (by omega : 120≤i)] at q
    simpa only [Nat.zero_add] using q
  let a := (i-221)/129
  let z := i-(221+129*a)
  have q := f a z (by unfold z a;omega) j (by unfold a;omega)
  rw [show 221+129*a+z=i by unfold z a;omega] at q
  simpa only [Nat.zero_add] using q

theorem reception (h : Seen (y 0) (post n) 11 85 initial)
    (p : Protected y (post n)) (f : Corridor y (post n) 221) :
    Repetition.Receipt y 0 (arrival n) := by
  have r := launch h p f (13*n)
  rwa [show post n-41*↑(13*n:Nat)=0 by unfold post;omega,
    show 221+129*(13*n)=arrival n by unfold arrival;omega] at r

theorem intact (h : Seen (y 0) (post n) 11 85 initial)
    (p : Protected y (post n)) (f : Corridor y (post n) 221) (l : i≤arrival n) :
    Lower (y i) 0 (11+i) := by
  induction i with
  | zero =>
    have r := Fork.westward h.1 (13*n)
    rw [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at r
    exact r.phase (by omega)
  | succ i ih =>
    have u := (ih (by omega)).next ((reception h p f).first.2 _ (by omega))
    intro j
    have z := steady p f i (by omega) (0-↑j) (by omega)
    rw [Nat.zero_add] at z
    rw [z,←Nat.add_assoc]
    exact u j

theorem finish (h : Seen (y 0) (post n) 11 85 initial)
    (p : Protected y (post n)) (f : Corridor y (post n) 221) :
    y (arrival n+7) (-2)=false ∧ Cycle.Miss y (arrival n+8) := by
  have u := (reception h p f).arrived
  have fire : Fire (y (arrival n)) := ⟨u.1,u.now.2⟩
  have g : Keep y (arrival n) 129 16 := by
    have r := f (13*n)
    rwa [show post n-41*↑(13*n:Nat)+16=16 by unfold post;omega,
      show 221+129*(13*n)=arrival n by unfold arrival;omega] at r
  have replay (t : Nat) (e : t≤8) (j : Int) (r : j≤0) :
      y (arrival n+t) j=run (y (arrival n)) t j :=
    g.replay (fun _ _ => rfl) (by omega) (by omega)
  obtain ⟨a,b,c⟩ := Cycle.written fire.write
  have q (t : Nat) (l : t<arrival n+8) : y t (-3)=beat 3 t := by
    by_cases w : t<arrival n
    · exact intact h p f (by omega) 3
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
    rw [replay _ (by omega) _ (by omega),
      show beat 3 (arrival n+j)=beat 3 j by
        unfold beat arrival ground field;rw [show (11+(221+1677*n+j))%13=(11+j)%13 by omega]]
    by_cases r : j<7
    · exact Cycle.intact fire r
    rw [show j=7 by omega,b]
    decide
  have r : y (arrival n+8) (-3)=true := by
    rw [replay _ (by decide) _ (by decide)]
    exact c
  have standard (j : Nat) : beat 3 (arrival n+j)=beat 3 j := by
    unfold beat arrival ground field;rw [show (11+(221+1677*n+j))%13=(11+j)%13 by omega]
  refine ⟨by rw [replay _ (by decide) _ (by decide)];exact a,q,r,
    by rw [standard];decide,⟨by omega,?_,?_,?_,r⟩,fun i l =>
      Cycle.dormant (fun k e => q k (by omega))⟩
  · rw [q _ (by omega),show arrival n+8-3=arrival n+5 by omega,standard];decide
  · rw [q _ (by omega),show arrival n+8-2=arrival n+6 by omega,standard];decide
  rw [q _ (by omega),show arrival n+8-1=arrival n+7 by omega,standard];decide

theorem display (h : Seen (y 0) (post n) 11 85 initial)
    (p : Protected y (post n)) (f : Corridor y (post n) 221) (l : k≤11) :
    Gate.Tag.read n y k=(Cycle.current (true,true) k).tape := by
  by_cases a : k<8
  · exact boot h p a
  obtain ⟨r,s⟩ := commands h p
  obtain ⟨z,g⟩ := finish h p f
  have t : Gate.Tag.offset n+20=arrival n+7 := by unfold Gate.Tag.offset arrival;omega
  have u : Gate.Tag.offset n+21=arrival n+8 := by unfold Gate.Tag.offset arrival;omega
  rcases show k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega with e|e|e|e
  · rw [e,r,Cycle.terminal.1]
  · rw [e,s,Cycle.terminal.2.1]
  · rw [e,Gate.Tag.late _ _ (by decide),Cycle.terminal.2.2.1]
    change [y (Gate.Tag.offset n+20) (-2)]=[false]
    rw [t,z]
  rw [e,Gate.Tag.late _ _ (by decide),Cycle.terminal.2.2.2]
  change Cycle.slot (!(y (Gate.Tag.offset n+21) (-3))) _=[]
  simp [u,g.2.1,Cycle.slot]

theorem positive (h : ∀ i≤post n+85,x i=Gate.board (post n) false true i) :
    (∀k≤11,Gate.Tag.read n (run x) k=(Cycle.current (true,true) k).tape) ∧
    Cycle.Miss (run x) (229+1677*n) := by
  have r := install h
  have p : Protected (run x) (post n) :=
    ⟨ordinary _ _ _ _,ordinary _ _ _ _,ordinary _ _ _ _,ordinary _ _ _ _⟩
  have f : Corridor (run x) (post n) 221 := fun _ => ordinary _ _ _ _
  rw [show 229+1677*n=arrival n+8 by unfold arrival;omega]
  exact ⟨fun _ l => display (y:=run x) r p f l,(finish (y:=run x) r p f).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
