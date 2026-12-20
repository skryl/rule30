import Rule30.TrackSpoolQuadEarly

/-! Both post-substitution turns now use T−6 readings. Neither
nested carry nor a prefix scan is computed by the observer. The
two terminal bits select the walk and Y script masks. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (text sample select phase full)
set_option Elab.async false
set_option maxHeartbeats 2000000

def slot (P : Word) (x : Row) (s : Nat) (z : Int) (p f u g y : Bool) (q : Q) (b : Bool) :=
  sample (product x s z q b) (text P g y (chunk P p f u q b))
def packet (P : Word) (x : Row) (s : Nat) (z : Int) (p f u g y : Bool) :=
  let h := fun q => slot P x s z p f u g y q false ++ slot P x s z p f u g y q true
  h ⟨false,false⟩ ++ h ⟨true,false⟩ ++ h ⟨false,true⟩ ++ h ⟨true,true⟩
def readLine (P : Word) (x : Row) (s : Nat) (z : Int) (p f u g y : Bool) : Nat → Word
  | 0 => []
  | n+1 => packet P x s z p f u g y ++ readLine P x s (lower z (radius P)) p f u g y n
def reused (P : Word) (x : Row) (s : Nat) (z : Int) (h t : Nat) (u y : Bool) :
    Switch.Config P :=
  let c := footer x s (z-8) (radius P) (lanes h t)
  ⟨Weave.slot (c u), readLine P x s (z-8) (phase t) (c false) u (c u) y (Switch.count t)⟩

variable {P w v : Word} {h t m s : Nat} {z : Int} {x : Row} {p b : Bool} {q : Q}

theorem chosenSlot (d : Live x s z q (layer P p (radius P) m b))
    (a : P≠[]) (f u g y : Bool) (e : Q) (c : Bool) :
    slot P (run x s) s z p f u g y e c=
      if decide (q=e ∧ b=c) then text P g y (chunk P p f u e c) else [] := by
  apply measured a (plenty P p f u g y e c)
  exact fun i l => lights d (within l _ _)

theorem contents (d : Live x s z q (layer P p (radius P) m b))
    (a : P≠[]) (f u g y : Bool) :
    packet P (run x s) s z p f u g y=text P g y (chunk P p f u q b) := by
  simp only [packet,chosenSlot d a]
  rcases q with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;> simp

theorem complete (d : Live x s z q (ribbon P p (radius P) m w))
    (a : P≠[]) (l : m≤w.length) (f u g y : Bool) :
    readLine P (run x s) s z p f u g y m=text P g y (line P p f u q (w.take m)) := by
  induction m generalizing w q z with
  | zero => exact (Switch.empty _ _ _).symm
  | succ m ih =>
    cases w
    · simp at l
    rw [readLine,contents (firstLayer d) a,ih (pass d) (by simpa using l),
      List.take_succ_cons,line,Switch.join];rfl

theorem dependent (d : Installed x s z P (radius P) h t w)
    (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t) (u y : Bool) :
    reused P (run x s) s z h t u y=
      Code.epoch (Switch.source P w) (2*(h+3+u.toNat)+y.toNat) := by
  have k : (Switch.data h t w).take (Switch.count t)=select h t w := by
    have f : (select h t w).length=Switch.count t := List.length_ofFn
    rw [Switch.data,←f,List.take_left]
  have r (c : Bool) := returnBit d c
  simp only [size,k] at r
  have m : Switch.count t≤(Switch.data h t w).length := by rw [size,lanes];omega
  simp only [reused,r,complete d a m,k,Switch.epoch,turns e l];rfl

end Rule30.TrackSpool.Quad
