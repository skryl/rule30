import Rule30.CompassGrowthCounterStoredClockRun

/-!
On the ordinary orbit every reload is linear in the current
occupied span, with a uniform constant for all finite tables.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k)

theorem span (w : Nat) (c : State k) :
    let j := 2*offset k w (total c)+level k (total c)+1
    2^(4*j+1)≤2*date p w c ∧ 2*date p w c<2^(4*j+2) := by
  let a := offset k w (total c)
  let m := total c
  let n := 2*a+level k m
  let b := radix k (2*a) m
  let d := distance (origin a) (2*a) k m
  let y := pack b c.pc.val m d
  have f : b=2^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  have g : 2^n<b := by
    rw [f,Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega
  have e : c.pc.val≤k := Nat.le_of_lt_succ c.pc.isLt
  have u : k<2^n := payload_fit k (2*a) m
  have t : n<2^n := Nat.lt_two_pow_self
  have r : m≤n ∧ a≤n := by unfold n level;omega
  have l : d<b := (enough (fresh a) k m).2.1
  have h : finish d<2^n := (enough (fresh a) k m).2.2
  have v : b=2*2^n := rfl
  have s : b^3≤y ∧ y<2*b^3 :=
    pack_size (show c.pc.val<b by omega) (show m<b by omega) l
  have x := Nat.mul_le_mul_left b s.1
  have z := Nat.mul_le_mul_left b s.2
  rw [Nat.mul_succ,Nat.mul_left_comm b 2] at z
  have j : 2^(4*(n+1))=b*b^3 := by
    rw [Nat.mul_comm 4,Nat.pow_mul,←f,Nat.pow_succ b 3,Nat.mul_comm]
  change 2^(4*(n+1)+1)≤2*(a+(b*y+(finish d-amount p c))) ∧
      2*(a+(b*y+(finish d-amount p c)))<2^(4*(n+1)+2)
  rw [Nat.pow_succ _ (4*(n+1)+1),Nat.pow_succ _ (4*(n+1)),j]
  omega

theorem canonical (c : State k) (n : Nat) :
    let u := state p (initial p c) n
    ∃ w, u.width=2*date p w (source p c n) := by
  cases n with
  | zero =>
    have e : reference p 0 c=initial p c := by
      rw [reference,show offset k 0 (total c)=0 by
        unfold offset level
        have := Nat.log2_le_self 0
        omega,origin,Ruler.origin]
      rfl
    have a := measured_at p 0 c
    rw [e] at a
    exact ⟨0,a.1.trans a.2⟩
  | succ n =>
    let u := state p (initial p c) n
    let v := post u
    have a : accepts p v=true := (loop p c n).2.1
    have t : relay p v=source p c (n+1) := (loop p c n).2.2.2.2.2.2.1
    have e := (post_ready (trajectory (installed p c) n).1).after (jump p v)
    change Scale.Fresh.Ready (Ruler.frame v.data (jump p v)) (-(v.width:Int)-2*↑(jump p v)) at e
    rw [show -(v.width:Int)-2*↑(jump p v)= -↑(v.width+2*jump p v:Nat) by omega] at e
    have f : (move p v).width=v.width+2*jump p v := measured e (Nat.le_refl _)
    refine ⟨v.width,?_⟩
    rw [state,Stop.successor]
    change (move p v).width=_
    rw [f,jump,if_pos a,t]
    rw [accepts,decide_eq_true_iff] at a
    have := after p v.width (source p c (n+1))
    omega

theorem gain (c : State k) :
    level k (total (Two.step p c))≤level k (total c)+2 := by
  cases e : p c.pc <;> simp only [level,total,Two.step,e] <;> first | omega | split <;> dsimp only <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
