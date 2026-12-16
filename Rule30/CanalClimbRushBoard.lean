import Rule30.CanalClimbRushReports

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

def bits (a b c d : Bool) (s : Nat) : Bool :=
  if s=204 then a else if s=227 then b else if s=232 then c else if s=274 then d else false

def board (n : Nat) (a b c d : Bool) : Row := fun i =>
  if i<point n 204 then stock (n+1) i else bits a b c d (i-139*↑n).toNat

variable (n : Nat) (a b c d : Bool)

theorem atPoint (s : Nat) (l : 204≤s) :
    board n a b c d (point n s)=bits a b c d s := by
  rw [board,if_neg (by unfold point;omega),show (point n s-139*↑n).toNat=s by
    unfold point;omega]

theorem pins :
    board n a b c d (point n 204)=a ∧ board n a b c d (point n 227)=b ∧
    board n a b c d (point n 232)=c ∧ board n a b c d (point n 274)=d :=
  ⟨atPoint n a b c d 204 (by decide),atPoint n a b c d 227 (by decide),
   atPoint n a b c d 232 (by decide),atPoint n a b c d 274 (by decide)⟩

theorem outside (j : Int) (i : j≠point n 204) (k : j≠point n 227)
    (l : j≠point n 232) (f : j≠point n 274) :
    board n a b c d j=stock (n+1) j := by
  rw [board]
  split
  · rfl
  have h : 107*↑(n+1:Nat)+93+↑(0:Nat)<j := by unfold point at *;omega
  have g : stock (n+1) j=false := clear (by omega) h
  unfold point at *
  rw [g,bits,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem supplied (s : Nat) (l : 204≤s)
    (q : ∀ j,204≤j → j<s → bits a b c d j=false) :
    Source (board n a b c d) n s := by
  refine ⟨l,?_⟩
  intro j u
  rw [board]
  split
  · rfl
  have h : 107*↑(n+1:Nat)+93+↑(0:Nat)<j := by unfold point at *;omega
  have g : stock (n+1) j=false := clear (by omega) h
  unfold point at *
  rw [g,q _ (by omega) (by omega)]

theorem prepared (s w z : Nat) (l : 204≤s)
    (q : ∀ i : Fin w,z.testBit i.val=bits a b c d (s+i.val)) :
    Has (board n a b c d) (point n s) w z := by
  intro i hi
  rw [show point n s+↑i=point n (s+i) by unfold point;omega,atPoint _ _ _ _ _ _ (by omega)]
  exact q ⟨i,hi⟩

theorem blank : board n false false false false=stock (n+1) := by
  funext i
  by_cases g : i<point n 204
  · exact if_pos g
  have h : 107*↑(n+1:Nat)+93+↑(0:Nat)<i := by unfold point at *;omega
  have q : stock (n+1) i=false := clear (by omega) h
  simp [board,bits,g,q]

end Rule30.CanalClimb.Rush
