import Rule30.HiddenFollowCountdownInput

/-!
Both infinite backgrounds, with their absolute phases, can be chosen
once. Up to 25 blank pairs align the finite patch. The projection onto
the time of the first hit still contains the original dot product.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile

def aligned (u : Data) : Data :=
  u ++ List.replicate ((26-u.length%26)%26) (false,false)

theorem aligned_size (u : Data) :
    (aligned u).length%26=0 ∧ (aligned u).length<u.length+26 ∧
    dot (aligned u)=dot u := by
  have z (v : Data) (n : Nat) :
      dot (v++List.replicate n (false,false))=dot v := by
    induction v with
    | nil =>
      simp only [List.nil_append]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change 0+dot (List.replicate n (false,false))=dot []
        rw [Nat.zero_add,ih]
    | cons a v ih =>
      obtain ⟨a,b⟩ := a
      rw [List.cons_append,dot,dot,ih]
  unfold aligned
  rw [List.length_append,List.length_replicate,z]
  omega

theorem backgrounds (a b : Bool) (u : Data) :
    (∀i,i<161 → load a b (aligned u) i=Tap.background 4 (160-i).toNat) ∧
    ∀i,port (aligned u).length+1333≤i → load a b (aligned u) i=lane false 0 (i-1) := by
  refine ⟨west a b (aligned u),fun i l => ?_⟩
  rw [(exterior a b (aligned u)).2 i l,lane,lane]
  have h := (aligned_size u).1
  rw [show (i-(port (aligned u).length+1193))%26=(i-1)%26 by unfold port;omega]

theorem measured (u : Data) :
    amount (aligned u)+dot u=16+158*(aligned u).length := by
  have z := (shape (aligned u)).2.2.2.2
  rwa [(aligned_size u).2.2] at z

variable {x : Row} {j : Int}

theorem Idle.samples (h : Idle x j) (i : Nat) : run x (time i) (j-161)=false := by
  induction i generalizing x with
  | zero =>
    have r := h.1.wait (t:=514) (q:=518) (fun s _ => h.2 s) rfl
    have z := r.head 519 (by decide)
    rw [Ruler.frame,show j-↑(span true)+↑(519:Nat)+↑(514:Nat)=j-161 by
      rw [show span true=1194 by rfl];omega] at z
    exact z.trans (by decide +kernel)
  | succ i ih =>
    rw [show time (i+1)=2388+time i by unfold time;omega,run_add]
    exact ih h.next

theorem stationary (a b : Bool) (u : Data) (i : Nat) (l : i≤amount u) :
    run (load a b u) (time i) 0=(a && b && decide (i=amount u)) := by
  cases e : a && b
  · exact ((installed a b u).off e).samples i
  rw [Bool.and_eq_true] at e
  rw [e.1,e.2]
  exact countdown _ _ l

end Rule30.HiddenFollow.Phase.Countdown
