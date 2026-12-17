import Rule30.TrackQuorumBankReplay

/-! One attempted age at a geometric date. A longer word cannot
masquerade as a shorter one. A differing octal digit reaches the
eastern register by the date of the comparison. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def date (p : CTS.Program) (k : Nat) := 8*(period p*8^k)

variable {i k n : Nat} {w : Word}

theorem splitOdd (a r n k : Nat) (l : n<a) (u : a<8^(k+1)) :
    ∃i m : Nat,i≤3*k+2 ∧ a+8^(k+1)*r=n+2^i*(2*m+1) := by
  obtain ⟨i,m,e⟩ := Ruler.decompose (a-n) (by omega)
  have p : 8^(k+1)=2^(3*k+3) := by rw [←Nat.mul_succ,Nat.pow_mul]
  have b : i≤3*k+2 := by
    by_cases f : i≤3*k+2
    · exact f
    have g := Nat.pow_le_pow_right (by decide : 0<2) (show 3*k+3≤i by omega)
    rw [←p] at g
    have v := Nat.le_mul_of_pos_right (2^i) (show 0<2*m+1 by omega)
    omega
  obtain ⟨d,q⟩ := Nat.pow_dvd_pow 2 (show i+1≤3*k+3 by omega)
  refine ⟨i,m+d*r,b,?_⟩
  rw [p,q,Nat.pow_succ,show 2*(m+d*r)+1=2*m+1+2*(d*r) by omega,
    Nat.mul_add (2^i) (2*m+1),←e,←Nat.mul_assoc (2^i) 2,←Nat.mul_assoc (2^i*2)]
  omega

theorem longer (h : k<w.length) (b : n≤8^k) :
    ∃i m : Nat,i≤3*k+2 ∧ Queue.launch 0 w=n+2^i*(2*m+1) := by
  let u := w.take k
  have l : u.length=k := by simp [u,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  obtain ⟨z,v,d⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0<(w.drop k).length by rw [List.length_drop];omega))
  have a : w=u++z::v := by rw [←d];exact (List.take_append_drop k w).symm
  let q := Queue.body u+1+8^k*(4+2*z.toNat)
  have x : Queue.launch 0 w=q+8^(k+1)*Queue.body v := by
    rw [a,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.append,l,Nat.pow_mul,
      show 2^3=8 by decide,Queue.body,Nat.mul_add (8^k) (4+2*z.toNat),Nat.pow_succ,
      Nat.mul_assoc (8^k) 8]
    unfold q;omega
  have e := TrackLyric.West.size u
  rw [l] at e
  have pos : 0<8^k := Nat.pow_pos (by decide)
  rw [x]
  apply splitOdd <;> unfold q <;> cases z <;> simp only [Bool.toNat_true,Bool.toNat_false,
    Nat.pow_succ] <;> omega

theorem arrives (p : CTS.Program) (h : i≤3*k+2) :
    0≤(Queue.panel p).tap i+↑(date p k) := by
  have a := Station.speed p i
  have b := Nat.mul_le_mul_left (period p) (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_add,Nat.pow_mul,show 2^3=8 by decide,show 2^2=4 by decide,
    ←Nat.mul_assoc] at b
  have d := (Station.timing p i).1
  unfold date;omega

theorem distinct (p : CTS.Program) (h : k<w.length) (b : n≤8^k) :
    replay p (Queue.launch 0 w) (date p k)≠replay p n (date p k) := by
  obtain ⟨i,m,r,e⟩ := longer h b
  let a := Queue.panel p
  have q : Rightmost (a.stream (Queue.launch 0 w)) (a.stream n) (a.tap i) := by
    rw [e]
    exact ⟨by rw [a.stride,decide_eq_true (by omega),Bool.xor_true];simp,
      fun j l => a.periodic n i _ j l⟩
  let j := a.tap i+↑(date p k)
  have y : (↑j.toNat:Int)=j := Int.toNat_of_nonneg (arrives p r)
  intro z
  have v := congrArg (fun g : Nat => g.testBit j.toNat) z
  dsimp only at v
  rw [replayBit,replayBit,y] at v
  exact (q.after (date p k)).1 v

end Rule30.TrackQuorum.Bank
