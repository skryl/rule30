import Rule30.TrackLyricWestVetoCM

/-! A predetermined path reading the real Queue head at each first
clearance. Its input is just elapsed time. The unbounded calibrated
tap function is retained here, unlike the simpler western edge path. -/
namespace Rule30.TrackLyric.West.Digits
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 900

variable {p : CTS.Program} {w v : Word} {n q k t : Nat}

theorem tailDrop (w : Word) (k : Nat) : w.drop (k+1)=w.tail.drop k := by
  cases w <;> simp

theorem divided (h : q+(Queue.body w+1)=scale k v) :
    q/8^k+Queue.body (w.drop k)=Queue.body v := by
  induction k generalizing w q with
  | zero =>
    rw [List.drop_zero,Nat.pow_zero,Nat.div_one]
    rw [scale,Nat.pow_zero,Nat.one_mul] at h
    omega
  | succ k ih =>
    rw [tailDrop,Nat.pow_succ',←Nat.div_div_eq_div_mul]
    exact ih (parity h).2

theorem suffix (o : opening p w k t) :
    ∃z,line p w k=w.drop k++z ∧
      t/period p/8^k=8^(w.length-k)*Queue.body z := by
  obtain ⟨z,a⟩ := Empty.tailPrefix p w k
  have d := divided (measured o).2
  rw [a,Queue.append,List.length_drop,Nat.pow_mul] at d
  exact ⟨z,a,Nat.add_right_cancel (d.trans (Nat.add_comm ..))⟩

theorem original (o : opening p w k t) (a : w.length≤k) :
    t/period p/8^(index p t)=Queue.body (line p w k) := by
  have d := divided (measured o).2
  rw [List.drop_eq_nil_of_le a,Queue.body,Nat.add_zero] at d
  rw [command o];exact d

theorem clean (z : Word) (m : Nat) :
    (8^m*Queue.body z+1)%2=1 ∧ (8^m*Queue.body z+1)/8%2=0 := by
  cases m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    cases z with
    | nil => decide
    | cons b y =>
      have := Queue.twice y
      rw [Queue.body]
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  | succ m =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have h : 8^m*Queue.body z=2*(8^m*(Queue.body z/2)) := by
      rw [Nat.mul_left_comm 2,Queue.twice]
    rw [h];omega

theorem low (a : q%2=0) (n : Nat) : ∃m,7*packed n q+1=8^0*(2*m+1) := by
  have r : packed n q%2≠1 :=
    fun f => show False by have := (Nat.and_mod_two_eq_one.mp f).1;omega
  exact ⟨7*(packed n q/2),by rw [Nat.pow_zero,Nat.one_mul];omega⟩

theorem nextDigit (a : q%2=1) (h : ∃m,7*packed n (q/8)+1=8^k*(2*m+1)) :
    ∃m,7*packed (n+1) q+1=8^(k+1)*(2*m+1) := by
  obtain ⟨m,e⟩ := h
  exact ⟨m,by rw [shift n a,Nat.pow_succ',Nat.mul_assoc,←e];omega⟩

theorem clearance (h : q+(Queue.body w+1)=scale k v)
    (a : (q/8^k+1)%2=1) (b : (q/8^k+1)/8%2=0) (l : q+8^k<8^n) :
    ∃m,7*packed n (q+8^k)+1=8^(k+1)*(2*m+1) := by
  induction k generalizing n w q with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one] at a b
    rw [Nat.pow_zero] at l ⊢
    cases n with
    | zero => rw [Nat.pow_zero] at l;omega
    | succ n => exact nextDigit a (low b n)
  | succ k ih =>
    obtain ⟨r,d⟩ := parity h
    rw [Nat.pow_succ',←Nat.div_div_eq_div_mul] at a b
    rw [Nat.pow_succ'] at l ⊢
    cases n with
    | zero => rw [Nat.pow_zero] at l;omega
    | succ n =>
      rw [Nat.pow_succ'] at l
      apply nextDigit (by omega)
      rw [Nat.add_mul_div_left _ _ (by decide : 0<8)]
      exact ih d a b (by omega)

theorem fromPack (h : ∃m,7*packed (Empty.width q) q+1=8^k*(2*m+1)) :
    first q=k := by
  obtain ⟨m,e⟩ := h
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul] at e
  have d := carry e
  rw [Nat.pow_succ] at d
  have hi := Nat.two_pow_pos (3*k)
  let x := 7*packed (Empty.width q) q
  change (x ^^^ (x+1))+1=_ at d
  have nz : (x ^^^ (x+1))≠0 := by omega
  have a : 3*k≤(x ^^^ (x+1)).log2 := (Nat.le_log2 nz).mpr (by omega)
  have b : (x ^^^ (x+1)).log2<3*k+1 := (Nat.log2_lt nz).mpr (by rw [Nat.pow_succ];omega)
  change (x ^^^ (x+1)).log2/3=k
  omega

def atHead (p : CTS.Program) (t : Nat) := t+period p*8^(index p t)
def lane (p : CTS.Program) (u : Nat) : Int :=
  (Queue.panel p).tap (3*(index p u-1)+1)+u

theorem result (o : opening p w k t) : index p (atHead p t)=k+1 := by
  obtain ⟨z,_,d⟩ := suffix o
  have a := clean z (w.length-k)
  rw [←d] at a
  rw [atHead,command o,index,Nat.add_mul_div_left _ _ (positive p)]
  exact fromPack (clearance (measured o).2 a.1 a.2 (fits _))

theorem head (o : opening p w k t) :
    run ((Queue.code p).row w) (atHead p t) (lane p (atHead p t))=false ↔
    (line p w k).head?=some true := by
  rw [lane,result o,Nat.add_sub_cancel,atHead,command o]
  have h := Contact.Open.raw o
  rw [Nat.pow_mul] at h
  exact h

end Rule30.TrackLyric.West.Digits
