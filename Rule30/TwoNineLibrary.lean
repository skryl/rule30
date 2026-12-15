import Rule30.TwoNineSwitch

/-!
All 9^9 functions in 387 turns. At each of nine stages the
next source reaches its chosen target. Merge it if the target
already has a processed source. Otherwise exchange two labels.
Unprocessed sources always retain unique images.
-/
namespace Rule30.Two.Feedback.Nine
set_option Elab.async false

namespace Switch

def known (f : State → State) (n : Nat) (b : State) :=
  (List.finRange 9).any (fun i => decide (i.val<n ∧ f i=b))

theorem known_iff (f : State → State) (n : Nat) (b : State) :
    known f n b=true ↔ ∃ i : State, i.val<n ∧ f i=b := by
  have m : ∀ i : State, i∈List.finRange 9 := by decide +kernel
  simp only [known,List.any_eq_true,decide_eq_true_eq,m,true_and]

def stage (f : State → State) (n : Nat) (d : Device) (s : State) :=
  d.seq (device (known f n (f s)) (d.action s) (f s))

def build (f : State → State) : Nat → Device
  | 0 => Device.skip
  | n+1 => stage f n (build f n) ⟨n%9,by omega⟩

structure Valid (f : State → State) (n : Nat) (d : Device) : Prop where
  done : ∀ i : State, i.val<n → d.action i=f i
  fresh : ∀ i j : State, n≤i.val → d.action i=d.action j → i=j

theorem cancel {m : Bool} {a b u v : State} (h : u≠a) (g : m=true → u≠b)
    (e : apply m a b u=apply m a b v) : u=v := by
  cases m
  · simp only [apply,if_neg h,and_true] at e
    split at e <;> split at e
    all_goals try split at e
    all_goals simp_all
  · simp only [apply,if_neg h,Bool.true_eq_false,and_false,if_false] at e
    split at e
    · exact False.elim (g rfl e)
    exact e

variable {f : State → State} {n : Nat} {d : Device} {s : State}

theorem Valid.next (h : Valid f n d) (t : s.val=n) :
    Valid f (n+1) (stage f n d s) := by
  constructor
  · intro i l
    rw [stage,Device.apply_seq,action,apply]
    by_cases a : i=s
    · subst i;rw [if_pos rfl]
    have ne : i.val≠s.val := fun z => a (Fin.ext z)
    have hi : i.val<n := by omega
    have c : d.action i≠d.action s := fun z => a (h.fresh s i (by omega) z.symm).symm
    rw [if_neg c,if_neg,h.done i hi]
    rintro ⟨e,g⟩
    have b : known f n (f s)=true :=
      (known_iff _ _ _).mpr ⟨i,hi,(h.done i hi).symm.trans e⟩
    exact Bool.noConfusion (g.symm.trans b)
  intro i j l e
  rw [stage,Device.apply_seq,Device.apply_seq,action,action] at e
  apply h.fresh i j (by omega)
  refine cancel (fun z => ?_) (fun k z => ?_) e
  · have r := h.fresh i s (by omega) z
    subst i;omega
  obtain ⟨j,a,b⟩ := (known_iff _ _ _).mp k
  have r := h.fresh i j (by omega) (z.trans (b.symm.trans (h.done _ a).symm))
  subst i;omega

theorem valid (f : State → State) (n : Nat) (l : n≤9) : Valid f n (build f n) := by
  induction n with
  | zero => exact ⟨fun _ a => by omega,fun _ _ _ h => h⟩
  | succ n ih =>
    rw [build]
    exact (ih (by omega)).next (Nat.mod_eq_of_lt (by omega))

theorem duration (f : State → State) (n : Nat) : (build f n).cost=43*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build,stage,Device.cost_seq,ih,cost,Nat.mul_succ]

end Switch

namespace Device

def map (f : State → State) := Switch.build f 9

theorem cost_map (f : State → State) : (map f).cost=387 := Switch.duration f 9
theorem apply_map (f : State → State) : (map f).action=f :=
  funext fun i => (Switch.valid f 9 (Nat.le_refl _)).done i i.isLt

theorem transfer {f : State → State} {x y : Row} {s : State}
    (h : (map f).Live x y s) : Held (Recurrent.frame x 387) y (f s) := by
  have a := (map f).run h
  rw [apply_map,show (map f).tape.length=387 from cost_map f] at a
  exact a

end Device
end Rule30.Two.Feedback.Nine
