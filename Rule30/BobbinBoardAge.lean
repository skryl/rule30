import Rule30.BobbinBoardTail
import Rule30.CompassQueueBinary

/-! The six-symbol exceptional case is incompatible with the
binary launch date. A high that could pay for exactly one last
five-cell birth must leave too many zeroes to its right. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Rotor.Front.Pair.Compass.Queue.Binary (age bounds body)
set_option Elab.async false
set_option maxRecDepth 12000

variable {t k i m d : Nat} {w v : Word} {r : Digit}

theorem costLimit (l : t≤k) (a : age k []<130*age t v) :
    2^(k-t)<26*(2*body v+5) := by
  have e : 2^k=2^t*2^(k-t) := by rw [←Nat.pow_add,Nat.add_sub_of_le l]
  rw [age,body,age,e,Nat.mul_assoc,Nat.mul_left_comm 130] at a
  have := Nat.lt_of_mul_lt_mul_left a
  omega

theorem limit (l : 0<v.length) (a : 2^d<26*(2*body v+5)) :
    d≤v.length+6 := by
  have g := (bounds v).2
  rw [Nat.pow_succ] at g
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v.length from l)
  by_cases h : d<v.length+7
  · omega
  have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.pow_add,show (2^7:Nat)=128 from rfl] at b
  omega

theorem noHigh (q : Digit) (z : (scan q v).ones=[]) :
    body v+1=2^v.length := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih =>
    cases b
    · have := ih (q+1) z
      rw [body,List.length_cons,Nat.pow_succ,show false.toNat=0 from rfl]
      omega
    contradiction

theorem isolated (h : (scan (phase t) v).ones=[r]) :
    ∃ i,i<v.length ∧ phase (t+i)=r ∧ body v+1=2^v.length+2^i := by
  induction v generalizing t with
  | nil => contradiction
  | cons b v ih =>
    cases b
    · change (scan (phase t+1) v).ones=[r] at h
      rw [←phase.add] at h
      obtain ⟨j,l,q,z⟩ := ih h
      refine ⟨j+1,by rw [List.length_cons];omega,by rw [show t+(j+1)=t+1+j by omega];exact q,?_⟩
      rw [body,List.length_cons,Nat.pow_succ,Nat.pow_succ,show false.toNat=0 from rfl]
      omega
    change phase t::(scan (phase t+1) v).ones=[r] at h
    obtain ⟨z,y⟩ := List.cons.inj h
    refine ⟨0,by simp,z,?_⟩
    have := noHigh _ y
    rw [body,List.length_cons,Nat.pow_succ,show true.toNat=1 from rfl]
    omega

theorem spacing (a : 4≤m ∨ phase t=4) (l : i<m)
    (h : lastChance (phase (t+m)) (phase (t+i))) :
    i+3≤m ∧ 4≤m := by
  have b : 4≤m ∨ t%5=4 := a.imp_right (fun h => congrArg Fin.val h)
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  all_goals
    have u := congrArg Fin.val p
    have v := congrArg Fin.val q
    simp [phase] at u v
    omega

theorem tooEarly (a : 4≤v.length ∨ phase t=4)
    (h : (scan (phase t) v).ones=[r]) (b : lastChance (phase (t+v.length)) r) :
    26*(2*body v+5)≤2^(v.length+6) := by
  obtain ⟨j,l,e,f⟩ := isolated h
  rw [←e] at b
  obtain ⟨c,g⟩ := spacing a l b
  have u := Nat.pow_le_pow_right (by decide : 0<2) c
  have z := Nat.pow_le_pow_right (by decide : 0<2) g
  rw [Nat.pow_add,show (2^3:Nat)=8 from rfl] at u
  rw [Nat.pow_add,show (2^6:Nat)=64 from rfl]
  omega

theorem shape (s : Digit) :
    0<(birth s).length ∧ (4≤(birth s).length ∨ s+1=4) := by
  decide +revert

theorem afterWrite (h : line source w t=true::v) :
    0<(line source w (t+1)).length ∧
      (4≤(line source w (t+1)).length ∨ phase (t+1)=4) := by
  rw [tick,h,takeOne,if_pos rfl,show table source t=birth (phase t) from rfl,
    List.length_append,phase.add]
  have g := shape (phase t)
  exact ⟨by omega,g.2.imp_left (by omega)⟩

theorem quietTail (l : t≤k) (e : line source w k=[])
    (a : age k []<130*age t (line source w t))
    (h : 0<(line source w t).length ∧
      (4≤(line source w t).length ∨ phase t=4)) :
    onlyThree (read w t).ones ∧ (read w t).ones.length≤6 := by
  have y := costLimit l a
  have p := limit h.1 y
  have g := twoWaves l e
  have b : work (read w t).write (read w t).ones≤6 := by omega
  refine ⟨?_,Nat.le_trans (enough _ _) b⟩
  rcases cheap b with good|⟨r,z,d,f⟩
  · exact good
  rw [read,scan.write] at d
  have u := tooEarly h.2 z d
  have := Nat.pow_le_pow_right (by decide : 0<2)
    (show (line source w t).length+6≤k-t by omega)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
