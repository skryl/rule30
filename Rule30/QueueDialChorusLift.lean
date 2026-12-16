import Rule30.QueueDialChorusFan

/-! An emitted flag occupies every address in the common window whenever any label bit is high. Its producing generation can depend on the input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

private theorem seek (w : Word) (r j : Nat) (l : j<(fan r w).length)
    (away : ∀k s : Nat,s≤zeros w → 2^r*k+s≠j) :
    ∃u v : Word,u.length=j ∧ fan r w=u++true::v := by
  induction w generalizing j with
  | nil => contradiction
  | cons b w ih =>
    cases b
    · have q : 0<j := by have := away 0 0 (Nat.zero_le _);omega
      have a : zeros (false::w)=zeros w+1 := by simp [zeros,List.count_cons]
      change j<(false::fan r w).length at l
      rw [List.length_cons] at l
      obtain ⟨u,v,e,f⟩ := ih (j-1) (by omega) (by
        intro k s g
        have := away k (s+1) (by omega)
        omega)
      refine ⟨false::u,v,by rw [List.length_cons];omega,?_⟩
      change false::fan r w=false::(u++true::v)
      rw [f]
    change j<(List.replicate (2^r) true++fan r w).length at l
    rw [List.length_append,List.length_replicate] at l
    change ∃u v : Word,u.length=j ∧ List.replicate (2^r) true++fan r w=u++true::v
    by_cases t : j<2^r
    · let m := List.replicate (2^r) true
      refine ⟨m.take j,List.replicate (2^r-j-1) true++fan r w,
        List.length_take_of_le (by simp [m];omega),?_⟩
      rw [←show m.take j++m.drop j=List.replicate (2^r) true from List.take_append_drop ..,
        List.append_assoc]
      unfold m
      rw [List.drop_replicate,show 2^r-j=2^r-j-1+1 by omega,List.replicate_succ (n:=2^r-j-1)]
      rfl
    have a : zeros (true::w)=zeros w := by simp [zeros,List.count_cons]
    obtain ⟨u,v,e,f⟩ := ih (j-2^r) (by omega) (by
      intro k s g
      have := away (k+1) s (by omega)
      rw [Nat.mul_succ] at this
      omega)
    exact ⟨List.replicate (2^r) true++u,v,by
      rw [List.length_append,List.length_replicate];omega,by rw [f,List.append_assoc]⟩

theorem locate {w : Word} {d i : Nat} (l : i<2^d) (p : true∈w) :
    ∃r u v, w.length+8+d≤r ∧ fan r w=u++true::v ∧
      paid w r+u.length=spot w.length d i := by
  obtain ⟨r,g,a,b,c⟩ := common l (quantity w) (List.count_pos_iff.mpr p)
  change paid w r≤spot w.length d i at a
  let j := spot w.length d i-paid w r
  have eq : paid w r+j=spot w.length d i := Nat.add_sub_of_le a
  have h : j<(fan r w).length := by
    rw [fanSize]
    rw [Nat.add_mul,Nat.mul_add] at b
    rw [paid,Nat.succ_mul] at eq
    omega
  obtain ⟨u,v,e,f⟩ := seek w r j h (by
    intro k s z t
    apply c (ones w+k) s z
    rw [Nat.mul_add,←Nat.add_assoc,Nat.add_assoc _ (2^r*k),t]
    exact eq)
  exact ⟨r,u,v,g,f,e.symm ▸ eq⟩

theorem present {w : Word} {d i : Nat} (l : i<2^d) (p : true∈w) :
    ∃v : Word,now w (4*spot w.length d i)=root (mark++v) := by
  obtain ⟨r,u,v,_,f,e⟩ := locate l p
  refine ⟨train v++train (fan 1 u),?_⟩
  have k : train (u++true::v)=train u++(mark++train v) := join token u (true::v)
  rw [←e,Nat.mul_add,more,generation,f,k,grow,List.append_assoc]

open Copper.Flag (scan scanned)
open Copper.Flag.State

theorem fresh (w : Word) : ¬carries (stock w) := by
  have z (x : Word) (q : Copper.Flag.State) (h : q=.init ∨ q=.one ∨ q=.two) :
      scan q (stock x)≠bad := by
    induction x generalizing q with
    | nil => simp only [stock,squash,scan];rcases h with rfl|rfl|rfl <;> decide
    | cons b x ih =>
      change scan q (Collision.input b++stock x)≠bad
      rw [scanned];apply ih
      rcases h with rfl|rfl|rfl <;> cases b <;> decide
  exact Copper.Flag.clean (z w _ (.inl rfl))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
