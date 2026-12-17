import Rule30.PentaTollSwiftWakeStreamMemory

/-!
Any odd spacing between stations works. Within a bounded number of
such hops, a fixed set of slots sees every phase visible at adjacent
stations. Each slot therefore changes repeatedly in the sequence of
batches and also controls a later bit at the same station repeatedly.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Rotor.Front.Pair.Compass.Pulse (dark)
open Rotor.Front.Pair.Compass.DoubleTape (Returns)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {x : Row} {d n k : Nat}

def length (n : Nat) := 2^(n+2)

theorem clearPeriod {b : Int} (h : Clear x b) (n : Nat) :
    Returns x (b-↑(n+2:Nat)) (length n) := by
  have r : Returns x b 1 := by
    intro i v
    by_cases u : i=b
    · rw [u];exact (dark h 1).1
    exact ((dark h 1).2 _ (by omega)).trans (h _ (by omega)).symm
  have a := r.deep (n+2)
  rw [Nat.one_mul] at a
  exact a

theorem restore (e : Mark x) (n : Nat) : Returns x (1-↑n) (length n) := by
  have a := clearPeriod e.2.2.2 n
  rw [show (3:Int)-↑(n+2:Nat)=1-↑n by omega] at a
  exact a

theorem period (h : Mark x) (j m : Nat) (l : k<n) :
    read x (j+length n*m) k=read x j k := by
  rw [frame,frame,show j+length n*m+k=length n*m+(j+k) by omega]
  exact (restore h n).repeatAt m (j+k) _ (by omega)

private theorem inverse (o : d%2=1) (n : Nat) :
    ∃ p q,d*p=1+2^n*q := by
  induction n with
  | zero => exact ⟨1,d-1,by simp;omega⟩
  | succ n ih =>
    obtain ⟨p,q,e⟩ := ih
    by_cases b : q%2=0
    · exact ⟨p,q/2,by rw [e,Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega]⟩
    refine ⟨p+2^n,(q+d)/2,?_⟩
    rw [Nat.mul_add,e,Nat.mul_comm d (2^n),Nat.add_assoc,←Nat.mul_add,
      Nat.pow_succ,Nat.mul_assoc,show 2*((q+d)/2)=q+d by omega]

theorem cover (h : Mark x) (o : d%2=1) (s n u : Nat) :
    ∃ m,m<length n ∧ ∀ v k,k<n →
      read x (s+d*m+v) k=read x (s+u+v) k := by
  obtain ⟨p,q,e⟩ := inverse o (n+2)
  let m := (p*u)%length n
  let a := (p*u)/length n
  have e1 : m+length n*a=p*u := Nat.mod_add_div _ _
  have v : d*m+length n*(d*a)=u+length n*(q*u) := by
    rw [Nat.mul_left_comm (length n) d,←Nat.mul_add,e1,←Nat.mul_assoc,e,
      Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rfl
  refine ⟨m,Nat.mod_lt _ (Nat.two_pow_pos _),fun j i l => ?_⟩
  have sum : s+d*m+j+length n*(d*a)=s+u+j+length n*(q*u) := by omega
  exact ((period h _ (d*a) l).symm.trans
    ((congrArg (fun t => read x t i) sum).trans (period h _ (q*u) l)))

theorem used (h : Mark x) (o : d%2=1) (s k : Nat) :
    ∃ m,m<2^(k+3) ∧
      let j := s+d*m
      read x (j+1) k≠read x j k ∧
      run (flip (run x (j+k)) j) 2 j≠read x j (k+2) := by
  obtain ⟨i,l,_,v,_⟩ := gate h k s
  obtain ⟨m,g,b⟩ := cover h o s (k+1) (i-s)
  have u : read x (s+d*m+1) k≠read x (s+d*m) k := by
    have a := b 0 k (by omega)
    rw [Nat.add_zero,Nat.add_zero,Nat.add_sub_of_le l] at a
    rw [a,b 1 k (by omega),Nat.add_sub_of_le l]
    exact v
  exact ⟨m,g,u,(active _ _ _).mpr u⟩

theorem changed (h : Mark x) (o : d%2=1) (s k : Nat) :
    ∃ m,m<2^(k+3) ∧ read x (s+d*(m+1)) k≠read x (s+d*m) k := by
  apply Classical.byContradiction
  intro no
  have eq (m : Nat) (l : m<length (k+1)) : read x (s+d*m) k=read x s k := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : read x (s+d*(m+1)) k=read x (s+d*m) k := by
        apply Classical.byContradiction
        intro g
        exact no ⟨m,show m<length (k+1) by omega,g⟩
      exact e.trans (ih (by omega))
  have all (u : Nat) : read x (s+u) k=read x s k := by
    obtain ⟨m,l,v⟩ := cover h o s (k+1) u
    exact (v 0 k (by omega)).symm.trans (eq m l)
  obtain ⟨i,l,_,v,_⟩ := gate h k s
  have a := all (i-s)
  have b := all (i+1-s)
  rw [Nat.add_sub_of_le l] at a
  rw [Nat.add_sub_of_le (by omega)] at b
  exact v (b.trans a.symm)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
