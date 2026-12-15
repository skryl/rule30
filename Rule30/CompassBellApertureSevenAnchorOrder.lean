import Rule30.CompassBellApertureSevenAnchorSchedule

/-!
The same fourteen ordered source instructions occur before both
positive and negative programmed outcomes, for every choice of the
terminal truth table.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Duet.Loop
open PairGate (Gate)

def launch (N : Nat) (a b : Bool) (t : Nat → Nat) (n : Nat) (p : Port) :=
  index (Duet.size N) (N+71) t (Duet.Loop.event n p) (indexAt N n p) (Duet.Loop.operand a b p)

variable {N : Nat} {g : Gate} {a b : Bool} {t : Nat → Nat}

theorem instructions (h : Timeline (Duet.initial N g a b) (Duet.size N) (N+71) (Duet.time N) t)
    (n : Nat) (z : n<N) (p : Port) :
    let j := launch N a b t n p
    t (Duet.Loop.event n p)≤j ∧ j<t (Duet.Loop.event n p+1) ∧ (configuration N g a b).tape.length≤j ∧
      Fires (726+tickAt p) (Scan.binary (Duet.Loop.operand a b p) false)
        (iterateSource CTS.next (configuration N g a b) j) := by
  obtain ⟨l,u⟩ := limits z p
  obtain ⟨v,_,q,_⟩ := portValue p a b
  have r := h.read l u (indexAt N n p) (by unfold indexAt;omega) (by unfold indexAt width;omega)
  dsimp only at r
  rw [shared N g a b _ (by omega) _ (by omega) (.inl (by omega)),atPort N n a b z] at r
  exact ⟨r.1,r.2.1,r.2.2.1,by
    simpa only [Fires,ScanHead.address,ScanHead.symbol,phaseAt] using r.2.2.2⟩

theorem inOrder (h : Timeline (Duet.initial N g a b) (Duet.size N) (N+71) (Duet.time N) t)
    (n m : Nat) (v : n<N) (u : m<N) (p q : Port) (e : n<m ∨ n=m ∧ p<q) :
    launch N a b t n p<launch N a b t m q := by
  have f : Duet.Loop.event n p<Duet.Loop.event m q ∨
      Duet.Loop.event n p=Duet.Loop.event m q ∧ indexAt N n p<indexAt N m q := by
    rcases e with l|⟨rfl,l⟩
    · have w := (portValue p a b).2.2.2.1
      unfold Duet.Loop.event Duet.time;omega
    have w := portOrder p q l
    unfold Duet.Loop.event indexAt;omega
  rcases f with r|⟨r,z⟩
  · exact Nat.lt_of_lt_of_le (instructions h n v p).2.1
      (Nat.le_trans (h.mono r (Nat.le_of_lt (limits u q).2)) (instructions h m u q).1)
  have k := Edge.reader.small (ScanHead.symbol (Duet.Loop.event m q) (Scan.binary (Duet.Loop.operand a b p) false))
  rw [show Edge.reader.base=423 by decide +kernel] at k
  rw [launch,launch,index,index,r]
  unfold ScanHead.relative
  omega

def Executed (N : Nat) (g : Gate) (a b : Bool) :=
  ∃ j : Nat → Port → Nat,
    (∀ n<N,∀ p,
      (configuration N g a b).tape.length≤j n p ∧
      Fires (726+tickAt p) (Scan.binary (Duet.Loop.operand a b p) false)
        (iterateSource CTS.next (configuration N g a b) (j n p)) ∧
      ∀ i≤j n p,¬table.Mark (iterateSource CTS.next (configuration N g a b) i)) ∧
    (∀ n<N,∀ m<N,∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q)

theorem generated (N : Nat) (g : Gate) (a b : Bool) : Executed N g a b := by
  have q : ∀ i<Duet.time N,¬alarm.fires (run (Duet.initial N g a b) i) :=
    (prelude (Duet.reader g) (d:=0) (Duet.standard N a b) (Duet.information N a b).1).silent
  obtain ⟨t,x,h,_,e⟩ := timeline (supported N g a b) (Duet.time N) q
  refine ⟨launch N a b t,?_,fun n u m v p r z => inOrder h n m u v p r z⟩
  intro n v p
  obtain ⟨_,w,c,b⟩ := instructions h n v p
  refine ⟨c,b,?_⟩
  intro i l
  exact e.avoid (Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le w (h.mono (limits v p).2 (Nat.le_refl _))))

theorem controls (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ N a b,
      Result ((Duet.install N g).row [a,b]) (p a b) (Duet.time N+49) ∧
      (positive N g a b ↔ p a b=true) ∧
      (p a b=false → ∀ i,¬CTS.halted (iterateSource CTS.next (configuration N g a b) i)) ∧
      Executed N g a b := by
  obtain ⟨g,u⟩ := Anchor.every p
  refine ⟨g,?_⟩
  intro N a b
  obtain ⟨x,y,z⟩ := u N a b
  exact ⟨x,y,z,generated N g a b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem phaseOfHead (N : Nat) (g : Gate) (a b : Bool) :
    ∃ j : Nat → Port → Nat,
      (∀ n<N,∀ p,
        let s := iterateSource CTS.next (configuration N g a b) (j n p)
        (configuration N g a b).tape.length≤j n p ∧ s.tape.head?=some true ∧
          s.phase.val=27+58*((726+tickAt p)%7)+15*(Duet.Loop.operand a b p).toNat ∧
          ∀ i≤j n p, ¬table.Mark (iterateSource CTS.next (configuration N g a b) i)) ∧
      (∀ n<N,∀ m<N,∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q) := by
  obtain ⟨j,h,t⟩ := generated N g a b
  refine ⟨j,?_,t⟩
  intro n l p
  obtain ⟨u,v,r⟩ := h n l p
  exact ⟨u,v.2.1,(congrArg Fin.val v.1).trans (selectedPhase a b p),r⟩

theorem afterTape {N : Nat} (g : Gate) (a b : Bool) (h : 0<N) (d : Nat)
    (m : table.Mark (iterateSource CTS.next (configuration N g a b) d)) :
    (configuration N g a b).tape.length+14*N≤d := by
  obtain ⟨j,w,t⟩ := phaseOfHead N g a b
  have add (n : Nat) (u : n<N) (p : Port) : j n 0+p.val≤j n p := by
    obtain ⟨k,v⟩ := p
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      let q : Port := ⟨k,by omega⟩
      have a : j n 0+k≤j n q := ih q.isLt
      have c := t n u n u q ⟨k+1,v⟩ (.inr ⟨rfl,show k<k+1 by omega⟩)
      dsimp only
      omega
  have first (n : Nat) (u : n<N) :
      (configuration N g a b).tape.length+14*n≤j n 0 := by
    induction n with
    | zero => exact (w 0 u 0).1
    | succ n ih =>
      have x := ih (by omega)
      have y : j n 0+13≤j n 13 := add n (by omega) 13
      have z := t n (by omega) (n+1) u 13 0 (.inl (by omega))
      omega
  have x := first (N-1) (by omega)
  have y : j (N-1) 0+13≤j (N-1) 13 := add _ (by omega) 13
  have z : j (N-1) 13<d := Nat.lt_of_not_ge (fun l =>
    (w (N-1) (by omega) 13).2.2.2 d l m)
  omega

end Rule30.Watched.Control.Seven.Edge.Anchor
