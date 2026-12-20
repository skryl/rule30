import Rule30.RingReleaseSweepCode

/-! At the second scan, each actual operand, including a substituted
one, updates the running value. Padding for the release leaves that
value undisturbed until it enters the next record. -/
namespace Rule30.RingRelease.Sweep
open RingScan Carry
open Link (Pair walk inbox waiting supplied Block)
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem offset {x y : Tape} {p r : Nat} {w : Word} (a : Block x p w)
    (b : ∀ i<w.length, y (r+i)=scan x (p+i)) :
    (state x (p+w.length),state y (r+w.length))=walk (state x p,state y r) w := by
  induction w generalizing p r with
  | nil => rfl
  | cons q w ih =>
    have k : x p=q := a 0 (by simp)
    have t : y r=scan x p := b 0 (by simp)
    have h : Block x (p+1) w := by
      intro i l
      rw [show p+1+i=p+(i+1) by omega,a _ (by simp;omega),tape,List.getElem?_cons_succ]
      rfl
    have g : ∀ i<w.length,y (r+1+i)=scan x (p+1+i) := by
      intro i l
      rw [show r+1+i=r+(i+1) by omega,show p+1+i=p+(i+1) by omega,b _ (by simp;omega)]
    have e : (state x (p+1),state y (r+1))=Link.advance (state x p,state y r) q := by
      rw [state,state,t,scan,state,k];rfl
    rw [List.length_cons,show p+(w.length+1)=p+1+w.length by omega,
      show r+(w.length+1)=r+1+w.length by omega,ih h g,e];rfl

theorem gate {y : Tape} {r d : Nat} {s : Op} {e : Bool} (v : Bool)
    (h : state y r=digit v) (b : Block y r (cell d s e)) :
    state y (r+count d)=digit (s.gate.eval v (s.bit ^^ e)) := by
  let x := tape (raw d s)
  obtain ⟨l,z⟩ := Link.split (installed d s)
  obtain ⟨a,_⟩ := Link.split l
  rw [List.length_append,lead_length,List.length_singleton,Nat.zero_add] at z
  have u := offset a (r:=r) (y:=y) (by
    intro i k
    rw [lead_length] at k
    rw [b _ (by rw [cell_length,count];omega),literal,delta,if_neg (by omega),
      Bool.xor_false,Nat.zero_add];rfl)
  rw [lead_length,Nat.zero_add,h,show (state _ 0,digit v)=inbox v by rfl,leading] at u
  have i : y (r+tap d)=(s.bit ^^ e) := by
    rw [b _ (by rw [cell_length,count];omega),literal,written,delta,if_pos rfl]
  have w : (state x (tap d+1),state y (r+(tap d+1)))=supplied v s.bit (s.bit ^^ e) := by
    have j : state y (r+tap d)=digit v := congrArg Prod.snd u
    change ((state x (tap d)).next (x (tap d)),(state y (r+tap d)).next (y (r+tap d)))=_
    unfold x
    rw [(prepare d s).1,(prepare d s).2,Link.write,j,i];rfl
  have p := offset z (r:=r+(tap d+1)) (y:=y) (by
    intro i k
    rw [Link.gateWidth] at k
    rw [Nat.add_assoc,b _ (by rw [cell_length,count];omega),literal,delta,
      if_neg (by omega),Bool.xor_false];rfl)
  change (state x _,state y _)=walk (state x _,state y _) _ at p
  rw [w,Link.operate,Link.gateWidth,Nat.add_assoc r] at p
  exact congrArg Prod.snd p

theorem transfer {y : Tape} {r d : Nat} {s : Op} {e : Bool} (v : Bool)
    (h : state y r=digit v) (b : ∀ i<width d, y (r+i)=tape (cell d s e) i) :
    state y (r+width d)=digit (s.gate.eval v (s.bit ^^ e)) := by
  have q : width d=count d+(2*d+4) := by unfold width count tap;omega
  have p := gate (d:=d) (s:=s) (e:=e) v h (fun i l => b i (by rw [cell_length] at l;omega))
  rw [q,←Nat.add_assoc]
  apply waitZero _ _ _ p
  intro i k
  rw [Nat.add_assoc,b _ (by omega),tape,List.getElem?_eq_none (by rw [cell_length];omega)];rfl

end Rule30.RingRelease.Sweep
