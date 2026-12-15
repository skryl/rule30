import Rule30.ForwardLoomSeamDelay

/-! Each of d+1 independent one-cell experiments replaces one
vacancy by 01. The extra 0001 joins the actual queue, keeping the
terminal command in the live phase regardless of the delay. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

theorem later_mark (k d l : Nat) :
    First (start (laterInput k d l)) (order k d l) ∧
      Sent (seed (laterInput k d l)) (finalTick k d) ∧
      Missing (seed (laterInput k d l)) (10*k+20*d+30) ∧
      firstGap (seed (laterInput k d l)) (finalTick k d) := by
  have t := (low_phase k d).reserved (v:=true::List.replicate l true) rfl rfl
  dsimp only at t
  rw [←(low_phase k d).position,List.append_assoc,List.singleton_append] at t
  have a : age (laterInput k d l) (streak k d++[false]) k+1=order k d l := by
    rw [age,steps,(lengths k 0 d l (by omega)).1,List.length_append,streak_length,
      List.length_singleton,order]
    omega
  have b : date (streak k d++[false]).length=finalTick k d := by
    simp [date,shift,streak_length,finalTick];omega
  have z : Sent (seed (laterInput k d l)) (finalTick k d) := b ▸ t.2.1
  refine ⟨?_,z,?_⟩
  · rw [←a];exact t.1
  rw [show finalTick k d=2*(10*k+20*d+30) by unfold finalTick;omega] at z ⊢
  exact (stationary _).both z.1

theorem negative (k j d l : Nat) : Prefix (revised k j d l) true (k+1+1+l) := by
  have g := (arrives k j).snoc (b:=true) rfl
  have t := ((g.waiting (d-j)).snoc (b:=true) rfl).ones l
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at t
  exact t

theorem splitAt (k j d l : Nat) (h : j≤d) :
    laterInput k d l=streak k j++false::(zeros (d-j)++true::List.replicate l true) := by
  have a : zeros d=zeros j++zeros (d-j) := by rw [←block,Nat.add_sub_of_le h]
  have b : zeros (d-j)++[false]=false::zeros (d-j) := by
    rw [zeros,←List.replicate_succ',List.replicate_succ]
  rw [laterInput,streak,a,←List.append_assoc,List.append_assoc (lead k++zeros j)]
  have t := congrArg (fun v => v++true::List.replicate l true) b
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at t
  rw [t];rfl

theorem substitute (k j d l : Nat) (h : j≤d) :
    let z := run (seed (laterInput k d l)) (contact k j)
    z 1=true ∧ changeOne z=run (seed (revised k j d l)) (contact k j) := by
  let v := zeros (d-j)++true::List.replicate l true
  have a := ((arrives k j).delivery (false::v)).2.2.2.2.2.2
  have b := (arrives k j).edit false v
  have c : contact k j=readTime (streak k j)+1 := by
    rw [contact,readTime,streak_length];omega
  rw [c,splitAt k j d l h]
  exact ⟨by rw [run_add];exact a,b⟩

theorem sustained (k j d l : Nat) (h : j≤d) (n : Nat) :
    edited (seed (laterInput k d l)) (contact k j) (2*n+1) 0=true := by
  rw [edited]
  split
  · rename_i r
    exact (later_mark k d l).2.2.1.2 n (by unfold contact at r;omega)
  rw [(substitute k j d l h).2,←run_add,Nat.add_sub_of_le (by omega)]
  exact (on (negative k j d l).negative).1 n

theorem deferred (k j d l : Nat) (h : j≤d) :
    let t := contact k j
    let u := revised k j d l
    let w := laterInput k d l
    let y := changeOne (run (seed w) t)
    finalTick k d=t+40*(d-j)+35 ∧ run (seed w) t 1=true ∧
      ¬alarm.eventually y ∧
      ∀ r m : Nat,total u+10*r≤20*m →
        decode (run y (total u-t+10*r)) m=repeatAt (k+1+1+l) := by
  obtain ⟨b,i⟩ := substitute k j d l h
  dsimp only
  rw [i]
  refine ⟨by unfold finalTick contact;omega,b,?_,?_⟩
  · rintro ⟨n,e⟩
    exact silent (negative k j d l).negative ⟨_,by rw [run_add];exact e⟩
  intro r m x
  have a : contact k j≤total (revised k j d l) := by
    rw [total,(lengths k j d l h).2,contact];omega
  rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le a]
  exact (negative k j d l).living x

end Rule30.ForwardLoom.Seam
