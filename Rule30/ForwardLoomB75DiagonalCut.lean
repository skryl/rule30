import Rule30.TrackChimeGate

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Stop a receiver at a prescribed time, admit the actual next cell,
then verify both continuations independently of every site farther east. -/

def front (r : Receiver) (u : Nat) : Receiver := {r with ticks:=u}

def routeWord (r : Receiver) (v : Nat) (b : Bool) := join 1 r.width v b.toNat
def tail (r : Receiver) (u v : Nat) (b : Bool) (w z : Nat) :=
  Receiver.history (routeWord r v b) (r.clock u) (r.ticks-u)=true ∧
  ∃k : Nat, Sixteen.Ending.check w z (r.ticks-u) (r.width+1)
    (routeWord r v b) 18446744073709551615 k=true

variable {x y : Row} {r : Receiver} {d u v h w z : Nat}

theorem crop (s : r.Set x d) (b : r.Calm h) (p : 9*d≤h) (a : 2≤r.width)
    (c : (front r u).Works d r.width v) :
    Has (frame x u) 0 r.width v := by
  let e := front r u
  let row : Row := fun j => if j<0 then e.bottom x j else x j
  have g (j : Int) (l : 0≤j) : x j=row j := by
    simp [row,show ¬j<0 by omega]
  have t : e.Set row d := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k l j m n
      rw [←Ruler.same g _ _ (by omega)]
      exact s.1.1 _ l _ m n
    · intro j l
      rw [←Ruler.same g _ _ (by omega)]
      exact s.1.2 _ l
    · intro j l
      rw [←g _ (by omega)]
      exact s.2 _ l
  have t' := (t.receive (y:=x) b p a c (by intro j l; exact if_pos l)).2
  intro j l
  rw [Ruler.same g _ _ (by omega)]
  exact t' j l

private theorem history {a c n t : Nat} (e : Receiver.history a c n=true) (l : t<n)
    (j : Nat) (p : j<2) : (evolve a t).testBit j=(c >>> (2*t)).testBit j := by
  induction n generalizing a c t with
  | zero => omega
  | succ n ih =>
    rw [Receiver.history,Bool.and_eq_true] at e
    cases t with
    | zero =>
      have z := congrArg (fun k : Nat => k.testBit j) (beq_iff_eq.mp e.1)
      simpa [evolve,Nat.testBit_and,p] using z
    | succ t =>
      rw [evolve,ih e.2 (by omega),←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega]

def input (r : Receiver) (x : Row) (u : Nat) := frame x u r.width

theorem listen (s : r.Set x d) (b : r.Calm h) (p : 9*d≤h) (a : 2≤r.width)
    (c : (front r u).Works d r.width v)
    (l : u≤r.ticks) (f : tail r u v (input r x u) w z) (e : LeftEq x (r.bottom y)) :
    LeftEq (frame x r.ticks) y ∧ Has (frame x r.ticks) 0 w z := by
  have seg := crop s b p a c
  have next : Has (frame x u) (0+↑r.width) 1 (input r x u).toNat := by
    intro k g
    rw [show k=0 by omega,Int.natCast_zero,Int.add_zero,Int.zero_add]
    exact (by decide : ∀q : Bool,q.toNat.testBit 0=q) _
  obtain ⟨past,k,path⟩ := f
  unfold routeWord at past
  have result := (Sixteen.Ending.begin (seg.append next)).advance path
  have prior : (front r u).Set x d := s
  have pairs (t : Nat) (lt : t<r.ticks) : Strip (frame x t) 0 2 (r.clock t) := by
    by_cases j : t<u
    · exact prior.pairs b p a c t j
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
    intro i q
    rw [Int.zero_add,Ruler.add,result.2 t (by omega) i q,history (t:=t) past (by omega) i q,
      Receiver.clock,Receiver.clock,←Nat.shiftRight_add,Nat.mul_add]
  have lower := Restart.realized (x:=x) (t:=0) (d:=r.ticks) (j:=r.ticks) (c:=r.clock)
    (y:=view y (-↑r.ticks)) (by intro j q;rw [run];exact e _ (by omega)) (by
      intro t q
      rw [Nat.zero_add,show (r.ticks:Int)-↑r.ticks-↑(0:Nat)=0 by omega]
      exact pairs t q)
  constructor
  · intro j q
    rw [frame,←Nat.zero_add r.ticks,lower _ (by omega),view]
    congr 1;omega
  have last := result.1
  rwa [←Ruler.add,Nat.add_sub_of_le l] at last

end Rule30.ForwardLoom.B75.Diagonal
