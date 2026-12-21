import Rule30.BobbinRelayRailTwinPrimed

/-!
One finite marker can have several admissible endings. The next
finite set of markers must cover *all* legal future traces, though
the same output alternative need not work on every extension.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Marks := List Trace

def trim (q : Carry) : Marks → Marks
  | [] => []
  | []::s => trim q s
  | (a::u)::s => if q==a then u::trim q s else trim q s

theorem trimmed {q : Carry} {u : Trace} {s : Marks} (h : u ∈ trim q s) : q::u ∈ s := by
  induction s with
  | nil => simp [trim] at h
  | cons a s ih =>
    cases a with
    | nil => exact List.mem_cons_of_mem _ (ih h)
    | cons b t =>
      rw [trim] at h
      split at h
      · rename_i e
        rw [beq_iff_eq] at e
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons.mpr (.inl (by rw [e]))
        exact List.mem_cons_of_mem _ (ih h)
      exact List.mem_cons_of_mem _ (ih h)

def check (l : Nat) : Nat → Nat → Trace → Trace → Marks → Bool
  | 0,_,_,_,s => decide ([] ∈ s)
  | f+1,w,u,q::a,s => if [] ∈ s then true else
    check l f (Repeat.nextBits q w) ((q::u).take 4) a (trim (readEnd l w) s)
  | f+1,w,u,[],s => if [] ∈ s then true else
    [cold,warm,hot].all fun q => !legal5 (q::u) ||
      check l f (Repeat.nextBits q w) ((q::u).take 4) [] (trim (readEnd l w) s)

variable {x : Tape} {n l w f : Nat} {u a : Trace} {s : Marks}

theorem checked (h : Window x n (l+2) w.testBit) (t : trace x n 4=u)
    (p : Future x n a) (e : check l f w u a s=true) :
    ∃b ∈ s, Future x (n+(l+2)) b := by
  induction f generalizing x w u a s with
  | zero =>
    rw [check,decide_eq_true_eq] at e
    exact ⟨[],e,rfl⟩
  | succ f ih =>
    by_cases v : [] ∈ s
    · exact ⟨[],v,rfl⟩
    cases a with
    | cons q a =>
      rw [future_cons] at p
      rw [check,if_neg v,←p.1] at e
      obtain ⟨b,r,y⟩ := ih (move h) (shift t) p.2 e
      exact ⟨_,trimmed r,future_cons.mpr ⟨emit h,y⟩⟩
    | nil =>
      rw [check,if_neg v] at e
      have z := five (push x) n
      rw [show 5=4+1 from rfl,trace,RingScan.recover,t] at z
      have g := List.all_eq_true.mp e (state (push x) n)
        (by cases state (push x) n <;> simp)
      rw [z,Bool.not_true,Bool.false_or] at g
      obtain ⟨b,r,y⟩ := ih (move h) (shift t) (a:=[]) rfl g
      exact ⟨_,trimmed r,future_cons.mpr ⟨emit h,y⟩⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
