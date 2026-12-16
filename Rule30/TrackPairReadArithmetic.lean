import Rule30.TrackPairReadPhases

/-! Arithmetic replacement of the transducer in the site function.
The implementation uses arithmetic on integers and a loop over the
fixed table. There is no loop over the proposal length. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000

def longest (p : CTS.Program) :=
  ((List.ofFn p.rules).map List.length).foldr Nat.max 0

def guard (p : CTS.Program) (n : Nat) := 4*(n+1)*(longest p+1)+3
def pitch (p : CTS.Program) (n : Nat) := (guard p n+1)*n
def getLength (r n sizes : Nat) := inclusive r n sizes/r^(n-1)

def plan (p : CTS.Program) (n x : Nat) : Option Nat :=
  if n=0 then some 0 else
  let s := guard p n
  let t := pitch p n
  let r := 2^t
  let flags := spread t n x
  let src := (4*rep r n+2*flags)%(r-8)
  let sizes := fill p List.length r n flags
  let chunks := fill p body r n flags
  let m := getLength r n sizes
  if m≤n then some (height n-(src+1)+height (n-m)*compact s n sizes chunks)
  else none

theorem ruleLength (p : CTS.Program) (i : Fin p.size) :
    (p.rules i).length≤longest p :=
  Queue.maxBound (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)

theorem totalSize (p : CTS.Program) (w : Word) :
    total (lengths (raw p w)) w.length≤w.length*longest p := by
  apply totalBound
  intro i _
  rw [lengths,rawAt]
  split
  · exact ruleLength ..
  exact Nat.zero_le _

theorem room (p : CTS.Program) (n : Nat) :
    let s := guard p n
    n<s ∧ 16≤2^(s+1) ∧ n<2^s ∧ 8^n≤2^(s+1)-8 ∧ n*longest p<s := by
  let s := guard p n
  have h : 3*n+3≤s := by
    unfold s guard
    rw [Nat.mul_succ]
    omega
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show 3*n+4≤s+1 by omega)
  rw [Nat.pow_add,Nat.pow_mul,show 2^3=8 by decide,show 2^4=16 by decide] at v
  have b := Nat.pow_pos (by decide : 0<8) (n:=n)
  have l := Nat.mul_le_mul_right (longest p) (show n≤4*(n+1) by omega)
  have k : n*longest p<s := by unfold s guard;rw [Nat.mul_succ];omega
  unfold s at v
  exact ⟨by omega,by omega,Nat.lt_trans (by omega : n<s) Nat.lt_two_pow_self,by omega,k⟩

theorem lengthsFit (p : CTS.Program) (w : Word) (a : 0<w.length) :
    total (lengths (raw p w)) w.length<2^(pitch p w.length) := by
  have v := Nat.le_mul_of_pos_right (guard p w.length+1) a
  have t := (room p w.length).2.2.2.2
  have h := totalSize p w
  apply Nat.lt_trans _ Nat.lt_two_pow_self
  unfold pitch
  omega

theorem extracted {f : Nat → Nat} {r n : Nat} (d : 1<r) (u : 0<n) (h : total f n<r) :
    getLength r n (poly r f n)=total f n := by
  cases n with
  | zero => omega
  | succ n =>
    have a : small r (partials f) (n+1) :=
      fun i v => Nat.lt_of_le_of_lt (totalUp f (show i+1≤n+1 from v)) h
    rw [getLength,cumulative d h,Nat.add_sub_cancel,atLast a]
    rfl

theorem sizeCorrect (p : CTS.Program) (w : Word) (u : 0<w.length) :
    let r := 2^(pitch p w.length)
    getLength r w.length (poly r (lengths (raw p w)) w.length)=(written p w).length := by
  have t := Nat.mul_pos (Nat.succ_pos (guard p w.length)) u
  exact (extracted (Nat.one_lt_two_pow (Nat.ne_of_gt t)) u (lengthsFit p w u)).trans
    (count p ⟨0,p.positive⟩ w).symm

theorem packCorrect (p : CTS.Program) (w : Word) (u : 0<w.length)
    (l : (written p w).length≤w.length) :
    let r := 2^(pitch p w.length)
    compact (guard p w.length) w.length (poly r (lengths (raw p w)) w.length)
      (poly r (codes (raw p w)) w.length)=body (written p w) := by
  obtain ⟨_,d,t,k,_⟩ := room p w.length
  simp only [pitch,Nat.pow_mul]
  exact compiled p w _ u d t k l

theorem planCorrect (p : CTS.Program) (w : Word) :
    plan p w.length (bits w)=
      if (written p w).length≤w.length then some (delay w (written p w)) else none := by
  by_cases e : w.length=0
  · have t : w=[] := by simpa using e
    subst w;rfl
  have u : 0<w.length := by omega
  obtain ⟨h,_,_,k,_⟩ := room p w.length
  have m : guard p w.length+1≤pitch p w.length := Nat.le_mul_of_pos_right _ u
  have a : w.length<pitch p w.length := by omega
  have b : 1<pitch p w.length := by omega
  have v := Nat.pow_le_pow_right (by decide : 0<2) m
  have t := source w a b (by omega)
  have f : fill p List.length (2^(pitch p w.length)) w.length
      (spread (pitch p w.length) w.length (bits w))=
      poly (2^(pitch p w.length)) (lengths (raw p w)) w.length :=
    filled p _ rfl w a b
  have g : fill p body (2^(pitch p w.length)) w.length
      (spread (pitch p w.length) w.length (bits w))=
      poly (2^(pitch p w.length)) (codes (raw p w)) w.length :=
    filled p _ rfl w a b
  simp only [plan,if_neg e,t,f,g,sizeCorrect p w u]
  split
  · rename_i l
    rw [packCorrect p w u l]
    rfl
  rfl

end Rule30.TrackPairRead.Wide
