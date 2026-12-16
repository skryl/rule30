import Rule30.ForwardLoomBobbinCubicBound

/-! Any release depth and any output residue. A whole block shares its guards. Each additional pulse costs exactly one initial position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

structure Strip where
  front : Tape
  mark : Digit
  back : Tape

def Strip.fill (v : Strip) (i : Nat) := v.front++List.replicate i v.mark++v.back
def Strip.width (v : Strip) := v.front.length+v.back.length

theorem length (v : Strip) (i : Nat) : (v.fill i).length=v.width+i := by
  rw [Strip.fill,List.length_append,List.length_append,List.length_replicate,Strip.width];omega

def even : Nat → Strip
  | 0 => ⟨[],3,[]⟩
  | k+1 => ⟨[3]++(clock k).left,0,(clock k).right++[3,3,3,3]⟩

theorem even_eq (n i : Nat) : (even n).fill i=release n i := by
  cases n <;> simp only [even,Strip.fill,release,pulse,load,middle,zeros,List.nil_append,
    List.append_nil,List.append_assoc]

theorem constant (k i : Nat) :
    Runs k (List.replicate i (if k%2=0 then 1 else 2)) (List.replicate i 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have f : send 0 (List.replicate i (if (k+1)%2=0 then 1 else 2))=
        ⟨0,List.replicate i (if k%2=0 then 1 else 2)⟩ := by
      by_cases h : k%2=0
      · rw [if_neg (show (k+1)%2≠0 by omega),if_pos h];exact span _ _ _ rfl _
      rw [if_pos (show (k+1)%2=0 by omega),if_neg h];exact span _ _ _ rfl _
    have t := (Runs.step f).chain ih
    rwa [Nat.add_comm 1 k] at t

def guard (r : Digit) := (r.val+3)%5

theorem gate (r : Digit) (i : Nat) :
    Runs 1 (pulse (guard r)++List.replicate i 1++pulse (5-guard r))
      (List.replicate i r) := by
  have a : ∀q,send 0 (pulse (guard q))=⟨⟨guard q,by unfold guard;omega⟩,[]⟩ :=
    by decide +kernel
  let q : Digit := ⟨guard r,by unfold guard;omega⟩
  have b : send q [1]=⟨q,[r]⟩ := by dsimp only [q];decide +revert +kernel
  have c : send q (pulse (5-guard r))=⟨0,[]⟩ := by dsimp only [q];decide +revert +kernel
  apply Runs.step
  rw [List.append_assoc,send.append,a,pre.nil]
  change send q (List.replicate i 1++pulse (5-guard r))=_
  rw [send.append,span q 1 r b,c,pre]
  simp only [List.append_nil]

def odd (n : Nat) : Strip := ⟨release n 1,1,release n 4⟩

theorem odd_eq (n i : Nat) : Runs (2*n+1) ((odd n).fill i) (pulse i) := by
  have w : Runs (2*n) (List.replicate i 1) (List.replicate i 1) := by
    simpa only [if_pos (show 2*n%2=0 by omega)] using constant (2*n) i
  exact (((releaseAt n 1).append w).append (releaseAt n 4)).chain (gate 3 i)

def timer (k : Nat) := if k%2=0 then even (k/2) else odd (k/2)
def limit (k : Nat) := 70*(k/2)^3+5

theorem timed (k i : Nat) : Runs k ((timer k).fill i) (pulse i) := by
  rw [timer]
  split
  · rw [even_eq]
    have h := releaseAt (k/2) i
    rwa [show 2*(k/2)=k by omega] at h
  have h := odd_eq (k/2) i
  rwa [show 2*(k/2)+1=k by omega] at h

theorem small (k : Nat) : (timer k).width≤limit k := by
  rw [timer,limit]
  split
  · have h := cubic (k/2) 0
    rw [←even_eq,length] at h
    omega
  change (release (k/2) 1).length+(release (k/2) 4).length≤_
  have a := cubic (k/2) 1
  have b := cubic (k/2) 4
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
