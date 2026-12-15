import Rule30.CompassBellApertureSevenAnchorPulse

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan Tag

theorem count (L R d : Nat) (x : Line) :
    (frame L R d x).length=Scan.period (exponent L R d)+width L R d+2 := by
  simp only [frame,board,Scan.first,List.length_append,List.length_cons,
    List.length_nil,ScanHead.cellCount]
  omega

theorem large (s : Row) (L R d : Nat) (p : 16≤d) :
    12692≤Scan.period (exponent L R d) ∧
    (input s L R).length≤Scan.period (exponent L R d) := by
  have e : Scan.period (exponent L R d)=Scan.period (exponent L R 0)*2^d := by
    rw [show exponent L R d=exponent L R 0+d by unfold exponent;omega,Scan.period,Scan.period,
      Nat.pow_add,Nat.mul_assoc]
  have a : 65536≤2^d := Nat.pow_le_pow_right (by decide : 0<2) p
  have q := Nat.mul_le_mul_left (Scan.period (exponent L R 0)) a
  have z := (ScanHead.codeBounds (frame L R 0 (initialLine s L))).2
  rw [count] at z
  have u := room L R 0
  have l : 2≤width L R 0 := by unfold width;omega
  rw [e]
  unfold Scan.period at *
  change _ ∧ (Edge.reader.encode (frame L R 0 (initialLine s L))).length≤_
  omega

theorem fitsInside (L R d : Nat) (x : Line) (p : 16≤d) :
    (table.encode (frame L R d x)).length≤Scan.period (exponent L R d)*(Scan.period (exponent L R d)-2) := by
  have q := Nat.mul_le_mul_left (Scan.period (exponent L R d))
    (show 12690≤Scan.period (exponent L R d)-2 by have := (large (wall 0) L R d p).1;omega)
  have z := (ScanHead.codeBounds (frame L R d x)).2
  rw [count] at z
  have u := room L R d
  have l : 2≤width L R d := by unfold width;omega
  unfold Scan.period at *
  change (Edge.reader.encode (frame L R d x)).length≤_
  omega

def Cost (q : Tag.Phase) (xs : Tape) (r : Tag.Phase) (ys : Tape) (bound : Nat) :=
  ∃ d, bound≤d ∧ table.Clear (table.state q xs) d (table.state r ys)

theorem Cost.more {q r s : Tag.Phase} {a b c : Tape} {x y : Nat}
    (h : Cost q a r b x) (g : Cost r b s c y) : Cost q a s c (x+y) := by
  obtain ⟨n,u,p⟩ := h
  obtain ⟨m,v,q⟩ := g
  exact ⟨n+m,Nat.add_le_add u v,p.add q⟩

theorem roundCost (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+2<Scan.period k) :
    Cost 0 (board k m t x r) 0 (board k m t x (r+1)) (Scan.period k) := by
  have a := advanceClock scheme k m t x r (by omega)
  dsimp only at a
  rw [decide_eq_false (by omega : ¬r+2=Scan.period k)] at a
  have b := progress scheme (continueScan scheme (Scan.period k) m t (stage (r+1)) x (power P x r))
    (by simp [Scan.second];omega)
  obtain ⟨n,_,p⟩ := a.trans b
  obtain ⟨d,u,q⟩ := (again scheme (Scan.period k) m t (stage (r+1)) x (P (power P x r))
    (carry false (accum (power P x r) m))).run
  simp only [third,List.length_append,List.length_cons,List.length_nil,ScanHead.cellCount] at u
  exact ⟨n+d,by omega,p.add q⟩

theorem scans {m k : Nat} (l : m≤2^k) (t : Time) (x : Line) :
    Cost 0 (board k m t x) (lastPhase k m x)
      (issued scheme (Scan.period k) m t x (lastPhase k m x))
      (Scan.period k*(Scan.period k-2)) := by
  have a (d : Nat) (e : d≤Scan.period k-2) :
      Cost 0 (board k m t x (Scan.period k-2-d)) (lastPhase k m x)
        (issued scheme (Scan.period k) m t x (lastPhase k m x)) (Scan.period k*d) := by
    have := Scan.positive k
    induction d with
    | zero =>
      have b := advanceClock scheme k m t x (Scan.period k-2) (by omega)
      dsimp only at b
      rw [decide_eq_true (by omega : Scan.period k-2+2=Scan.period k)] at b
      obtain ⟨n,_,h⟩ := b.trans (progress scheme (issueScan scheme l t (stage (Scan.period k-2+1)) x)
        (by simp [Scan.second];omega))
      exact ⟨n,by simp,h⟩
    | succ d ih =>
      have b := roundCost k m t x (Scan.period k-2-(d+1)) (by omega)
      rw [show Scan.period k-2-(d+1)+1=Scan.period k-2-d by omega] at b
      rw [Nat.mul_succ,Nat.add_comm (Scan.period k*d) (Scan.period k)]
      exact b.more (ih (by omega))
  simpa only [Nat.sub_self] using a (Scan.period k-2) (Nat.le_refl _)

theorem refresh {s : Row} {L R d : Nat} {x : Line}
    (h : Support s L R) (g : Link s L d x) (q : ¬alarm.fires (run s d)) :
    ∃ z,Link s L (d+1) z ∧
      ∃ m, 0<m ∧ Scan.period (exponent L R d)*(Scan.period (exponent L R d)-2)≤m ∧
      table.Clear (table.state 0 (frame L R d x)) m (table.state 0 (frame L R (d+1) z)) := by
  have a := g.advance h
  have b (i : Nat) (_ : i<width L R d) : Scan.probe scheme (Edge.phase d) x i=false :=
    Bool.eq_false_iff.mpr (fun e => q ((g.test h.apart i).mp e).2)
  have c := scans (room L R d) (Edge.phase d) x
  rw [notMarked scheme b _ _ (a.appended h),←Scan.twice] at c
  obtain ⟨n,v,y⟩ := c
  obtain ⟨j,p,r⟩ := progress scheme (again scheme (Scan.period (exponent L R d+1))
    (width L R d+scheme.extra) (Edge.phase d+1) Scan.clock
    (produceBy scheme (Edge.phase d) x) (produceBy scheme (Edge.phase d) x)
    (lastPhase (exponent L R d) (width L R d) x)) (by simp [third];omega)
  refine ⟨_,a,n+j,by omega,by omega,?_⟩
  rw [frame,frame,Edge.later,growth]
  exact y.add r

end Rule30.Watched.Control.Seven.Edge.Anchor
