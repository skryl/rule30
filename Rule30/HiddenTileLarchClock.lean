import Rule30.HiddenTileLarchDesk

/-! A fixed time-zero receiver. One 45-tick inverse pass prepares
it. Thereafter its dormant aperture supports infinitely many
raw misses, with no externally supplied pulses. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
open Yew (closed)

def beat (w : Nat) := 101*2^w
def trial (w k : Nat) := 45+beat w*k
def phase (t : Nat) := stock (20+t)
def tone (t : Nat) := Birch.pair (phase t (-1)) (phase t 0)
def pending := Restart.under tone 44 45 (view desk (-45))
def Ready (x : Row) (w : Nat) := ∀i,-↑w≤i → i< -1 → x i=pending i
def watch (x : Row) : Row := fun i => if i< -1 then x i else stock 20 i

variable {x : Row} {w k : Nat}

theorem watch.high (x : Row) (t : Nat) (i : Int) (l : -1≤i) :
    frame (watch x) t i=phase t i := by
  have e : ∀i≥ -1,watch x i=stock 20 i := fun _ h => if_neg (by omega)
  exact (Ruler.same e t i l).trans
    (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)

theorem pending.starts : frame (watch pending) 45=closed desk := by
  have a (r : Nat) (_ : r<45) :
      Strip (frame (watch pending) (0+r)) (44-↑(45:Nat)-↑(0:Nat)) 2 (tone r) := by
    rw [Nat.zero_add,show (44:Int)-↑(45:Nat)-↑(0:Nat)= -1 by omega]
    intro i l
    rw [watch.high _ _ _ (by omega),tone]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
    rw [show (-1:Int)+↑(1:Nat)=0 by omega]
    exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
  have q := Restart.realized (t:=0) (x:=watch pending) (y:=view desk (-45))
    (j:=44) (d:=45) (c:=tone) (fun _ l => if_pos (by omega)) a
  funext i
  rw [closed]
  split
  · rw [frame,←Nat.zero_add 45,q _ (by omega),view,show (-45:Int)+(i+↑(0+45:Nat))=i by omega]
  rw [watch.high _ _ _ (by omega),phase,stock]
  exact bit.same (by omega)

theorem Ready.cycle (h : Ready x w) (a : 2≤w) (k : Nat) :
    ∀i≥ -(w:Int),frame (watch x) (trial w k) i=closed desk i := by
  have e : ∀i≥ -(w:Int),watch x i=watch pending i := by
    intro i l
    rw [watch,watch];split
    · exact h _ l (by assumption)
    rfl
  have m : 3≤2^w := Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) a)
  have p : ∀u≥ -(w:Int),frame (closed desk) (beat w) u=closed desk u := by
    intro u f
    have g := closed.clock desk w (n:=2^w-3) (by rw [Nat.sub_add_cancel m];exact Nat.dvd_refl _) u (by omega)
    rwa [Yew.wait,Nat.sub_add_cancel m] at g
  have power (z : Nat) : ∀u≥ -(w:Int),frame (closed desk) (beat w*z) u=closed desk u := by
    induction z with
    | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
    | succ z ih =>
      intro u f
      rw [Nat.mul_succ,Ruler.add]
      exact (Ruler.same ih _ _ f).trans (p _ f)
  intro i l
  rw [Ruler.same e _ i l,trial,Ruler.add,pending.starts]
  exact power k i l

end Rule30.HiddenTile.Larch
