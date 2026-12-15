import Rule30.CompassAbacusPath

/-!
A first pass accumulates the quotient or product. The end token
observes the residue and chooses the branch. A second pass either
keeps the quotient or reconstructs the original amount.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

theorem nextLap (p : Program) (i r : Nat) :
    phase p i r + lap p = phase p i (r+1) := by
  unfold phase field lap
  rw [Nat.mul_succ]
  omega

theorem rollover (p : Program) (i : Nat) :
    phase p i 6 = phase p i 0 + period p := by
  unfold phase field period lap
  omega

theorem firstToken (p : Program) (i n : Nat) :
    Acts p (phase p i (n%6)) (datum p) (phase p i ((n+1)%6))
      (copies (payload p) ((fetch p i).digit (n%6))) := by
  have m := room p i (n%6) (by omega)
  have f := lap_min p
  have a := delayed p (phase p i (n%6)) (lap p-2) (by omega) (by omega)
  rw [address _ _ _ _ (by decide),show phase p i (n%6)+2+(lap p-2)=
    phase p i (n%6)+lap p by omega,nextLap] at a
  by_cases h : n%6=5
  · rw [show (n+1)%6=0 by omega]
    rw [show n%6+1=6 by omega,rollover] at a
    exact a.wrap
  rw [show (n+1)%6=n%6+1 by omega]
  exact a

theorem accumulate (p : Program) (i n : Nat) :
    Acts p (phase p i 0) (copies (datum p) n) (phase p i (n%6))
      (copies (payload p) ((fetch p i).payload n)) := by
  induction n with
  | zero => rw [Op.start];exact .nil _ _
  | succ n ih =>
    rw [Op.repeat,combine (payload p),copies]
    exact ih.join (firstToken p i n)

def tape (p : Program) (n : Nat) := copies (datum p) n ++ ender

def middle (p : Program) (i n : Nat) :=
  copies (payload p) ((fetch p i).payload n) ++ trailer p i (n%6)

theorem firstPass (p : Program) (i n : Nat) :
    Acts p (phase p i 0) (tape p n) (phase p i (n%6)+2) (middle p i n) := by
  have g := room p i (n%6) (by omega)
  have a := fire p (phase p i (n%6)) (by omega)
  rw [show table p (phase p i (n%6))=trailer p i (n%6)
    from address p i (n%6) 0 (by decide)] at a
  exact (accumulate p i n).join a

theorem manyCopies (w : Word) (n m : Nat) :
    copies (copies w m) n=copies w (n*m) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,ih,Nat.succ_mul,combine]

theorem convert (p : Program) (i r m : Nat) (h : r<6) :
    Acts p (phase p i r+2) (copies (payload p) m) (phase p i r+2)
      (copies (datum p) (m*(fetch p i).factor r)) := by
  have f := room p i r h
  have a := pulse p (phase p i r+2) (period p-1) (by omega) (by omega)
  rw [address _ _ _ _ (by decide),show phase p i r+2+1+(period p-1)=
    phase p i r+2+period p by omega] at a
  rw [←manyCopies]
  exact a.wrap.many m

theorem finishPass (p : Program) (i r : Nat) (h : r<6) :
    Acts p (phase p i r+2) (guard p i r) (dest p i r)
      (copies (datum p) ((fetch p i).residual r)++ender) := by
  have f := room p i r h
  have a := delayed p (phase p i r+2)
    (period p+dest p i r-(phase p i r+4)) (by omega) (by omega)
  rw [show phase p i r+2+1=phase p i r+3 by omega,
    address _ _ _ _ (by decide),show phase p i r+2+2+
      (period p+dest p i r-(phase p i r+4))=dest p i r+period p by omega] at a
  exact a.wrap

theorem secondPass (p : Program) (i n : Nat) (h : fetch p i≠.stop) :
    Acts p (phase p i (n%6)+2) (middle p i n) (dest p i (n%6))
      (tape p ((fetch p i).out n)) := by
  rw [middle,trailer,if_neg h,tape,Op.out,combine,List.append_assoc]
  exact (convert p i _ _ (by omega)).join (finishPass p i _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Abacus
