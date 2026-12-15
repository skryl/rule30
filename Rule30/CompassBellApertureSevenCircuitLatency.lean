import Rule30.CompassBellApertureSevenCircuitSource

/-!
Quantitative scan intervals. One frame refresh takes at least L(L-2)
binary source steps for clock length L. Once the clock is long enough,
every token of the starting frame has already reached the head.
-/
namespace Rule30.Watched.Control.Seven.Edge.ScanHead
open Scan Token Tag

theorem cellCount (n : Nat) (a : Nat → Token) : (cells n a).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [longer,List.length_append,ih];rfl

theorem count (w : List Bool) (d : Nat) (x : Line) :
    (frame w d x).length=Scan.period (scale w d)+extent w d+2 := by
  simp only [frame,board,Scan.first,List.length_append,List.length_cons,List.length_nil,cellCount]
  omega

theorem codeBounds (l : List Token) :
    l.length≤(reader.encode l).length ∧ (reader.encode l).length≤6345*l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a as ih =>
    have w : (reader.token a).length=reader.width a := by
      have h := reader.spacing a
      rw [Table.token,List.length_append,List.length_replicate,List.length_cons,List.length_replicate]
      omega
    have u : reader.width a≤6345 := by
      rw [Table.width,show reader.base=423 by decide +kernel]
      have := (reader.delta a).isLt
      omega
    have v := reader.spacing a
    have h : reader.encode (a::as)=reader.token a++reader.encode as := rfl
    rw [h,List.length_append,w,List.length_cons]
    omega

theorem large (w : List Bool) (d : Nat) (p : 16≤d) :
    12692≤Scan.period (scale w d) ∧
    (tape w).length≤Scan.period (scale w d) := by
  have e : Scan.period (scale w d)=Scan.period (scale w 0)*2^d := by
    rw [show scale w d=scale w 0+d by unfold scale;omega,Scan.period,Scan.period,
      Nat.pow_add,Nat.mul_assoc]
  have a : 65536≤2^d := Nat.pow_le_pow_right (by decide : 0<2) p
  have q := Nat.mul_le_mul_left (Scan.period (scale w 0)) a
  have z := (codeBounds (frame w 0 (base w))).2
  rw [count] at z
  have u := enough w 0
  have l : 2≤extent w 0 := by unfold extent;omega
  rw [e]
  unfold Scan.period at *
  unfold tape;omega

theorem fitsInside (w : List Bool) (d : Nat) (x : Line) (p : 16≤d) :
    (reader.encode (frame w d x)).length≤Scan.period (scale w d)*(Scan.period (scale w d)-2) := by
  have q := Nat.mul_le_mul_left (Scan.period (scale w d))
    (show 12690≤Scan.period (scale w d)-2 by have := (large w d p).1;omega)
  have z := (codeBounds (frame w d x)).2
  rw [count] at z
  have u := enough w d
  have l : 2≤extent w d := by unfold extent;omega
  unfold Scan.period at *
  omega

def Cost (q : Tag.Phase) (xs : Tape) (r : Tag.Phase) (ys : Tape) (bound : Nat) :=
  ∃ d, bound≤d ∧ reader.Clear (reader.state q xs) d (reader.state r ys)

theorem Cost.more {q r s : Tag.Phase} {a b c : Tape} {x y : Nat}
    (h : Cost q a r b x) (g : Cost r b s c y) : Cost q a s c (x+y) := by
  obtain ⟨n,u,p⟩ := h
  obtain ⟨m,v,q⟩ := g
  exact ⟨n+m,Nat.add_le_add u v,p.add q⟩

theorem roundCost (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+2<Scan.period k) :
    Cost 0 (board k m t x r) 0 (board k m t x (r+1)) (Scan.period k) := by
  have a := advanceClock model k m t x r (by omega)
  dsimp only at a
  rw [decide_eq_false (by omega : ¬r+2=Scan.period k)] at a
  have b := progress model (continueScan model (Scan.period k) m t (stage (r+1)) x (power P x r))
    (by simp [Scan.second];omega)
  obtain ⟨n,_,p⟩ := a.trans b
  obtain ⟨d,u,q⟩ := (again model (Scan.period k) m t (stage (r+1)) x (P (power P x r))
    (carry false (accum (power P x r) m))).run
  simp only [third,List.length_append,List.length_cons,List.length_nil,cellCount] at u
  exact ⟨n+d,by omega,p.add q⟩

theorem scans {m k : Nat} (l : m≤2^k) (t : Time) (x : Line) :
    Cost 0 (board k m t x) (lastPhase k m x)
      (issued model (Scan.period k) m t x (lastPhase k m x))
      (Scan.period k*(Scan.period k-2)) := by
  have a (d : Nat) (e : d≤Scan.period k-2) :
      Cost 0 (board k m t x (Scan.period k-2-d)) (lastPhase k m x)
        (issued model (Scan.period k) m t x (lastPhase k m x)) (Scan.period k*d) := by
    have := Scan.positive k
    induction d with
    | zero =>
      have b := advanceClock model k m t x (Scan.period k-2) (by omega)
      dsimp only at b
      rw [decide_eq_true (by omega : Scan.period k-2+2=Scan.period k)] at b
      obtain ⟨n,_,h⟩ := b.trans (progress model (issueScan model l t (stage (Scan.period k-2+1)) x)
        (by simp [Scan.second];omega))
      exact ⟨n,by simp,h⟩
    | succ d ih =>
      have b := roundCost k m t x (Scan.period k-2-(d+1)) (by omega)
      rw [show Scan.period k-2-(d+1)+1=Scan.period k-2-d by omega] at b
      rw [Nat.mul_succ,Nat.add_comm (Scan.period k*d) (Scan.period k)]
      exact b.more (ih (by omega))
  simpa only [Nat.sub_self] using a (Scan.period k-2) (Nat.le_refl _)

end Rule30.Watched.Control.Seven.Edge.ScanHead
