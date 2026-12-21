import Rule30.ComplexityWindowStock
import Rule30.BobbinRelayRailProfileRelease

/-!
A long simultaneous pair of Q trains makes the intervening stock
periodic. The inputs and outputs need not start in the same phase.
This compares forward executions. It uses no preloading contract.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {a b : Ray} {x : Tape} {s t u v i j d n w k l r : Nat}

theorem cropLength (a : Ray) (t k : Nat) : (crop a t k).length=k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [crop,List.length_cons,ih]

theorem sampleEq (e : crop a s k=crop b t k) (h : i<k) :
    a (s+i)=b (t+i) := by
  induction i generalizing s t k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact (List.cons.inj e).1
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show s+(i+1)=s+1+i by omega,show t+(i+1)=t+1+i by omega]
      exact ih (s:=s+1) (t:=t+1) (k:=k) (List.cons.inj e).2 (by omega)

theorem offsetWords (e : crop a s k=crop b t k) (h : i+l≤k) :
    word a (s+i) l=word b (t+i) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [word,word,ih (by omega),Nat.add_assoc s,Nat.add_assoc t,sampleEq e (by omega)]

theorem offsetCycle (e : crop (ray x w) s (47*w+22)=crop clock t (47*w+22)) :
    ∀i≤w,Cycle (ray x i) 12 := by
  have p := Proof.verified
  have z : Span Proof.data.back (ray x w) s (47*w) := by
    intro j l h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [offsetWords e (by omega)]
    exact startAt p.arrival _
  exact fun i l => (inside p x w z i l).1

/-- Take an earlier interval of an observed inverse history. -/
theorem portion (e : trace (steps x u) n k=crop a 0 k)
    (eq : u=t+r) (h : r+l≤k) :
    trace (steps x t) n l=crop a r l := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eq,steps_add,Nat.add_assoc,Profile.join,reverse_cancel,cropJoin,Nat.zero_add] at e
  have g := (List.append_inj e ((Profile.size _ _ _).trans (cropLength _ _ _).symm)).2
  rw [Profile.join,cropJoin] at g
  exact (List.append_inj g ((Profile.size _ _ _).trans (cropLength _ _ _).symm)).1

/-- Simultaneous leading Q trains at two cuts of the same orbit.
The downstream clock may start later and have another phase and length. -/
theorem overlap (h : Distance x n i) (q : Distance (steps x d) (n+w) j)
    (inLong : d+(47*w+22)≤12*i) (outLong : 47*w+22≤12*j) :
    ∀p<w,reserve 1 (drop x n) p=drop x n p := by
  let y := drop (steps x (12*i)) n
  have f : trace (steps x (12*i)) (n+w) (12*i)=crop (ray y w) 0 (12*i) := by
    rw [Profile.step,show trace _ _ _ = stack i from h,rays]
  have g : trace (steps x (d+12*j)) (n+w) (12*j)=crop clock 0 (12*j) := by
    rw [steps_add,cropClock]
    exact q
  let L := 47*w+22
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le inLong
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le outLong
  have u := portion f (t:=d+L) (r:=a) (l:=L) ha (by dsimp [L];omega)
  have v := portion g (t:=d+L) (r:=b) (l:=L) (by dsimp [L];omega) (by dsimp [L];omega)
  have cyc := offsetCycle (u.symm.trans v)
  have z : reserve i y=drop x n := by
    dsimp only [y]
    rw [Repeat.before,show trace _ _ _ = stack i from h,reserve,Repeat.unpacked]
  intro p l
  rw [←z,pool,passive cyc _ p l,passive cyc _ p l]

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
