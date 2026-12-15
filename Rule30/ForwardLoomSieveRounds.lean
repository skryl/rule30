import Rule30.ForwardLoomSieveRaw

/-! While E survives, each full pass divides one arm by three
and the other by two. Loss of divisibility before the last pass
is irreversible. -/
namespace Rule30.ForwardLoom.Sieve
open Token

theorem triplets (m : Nat) : Sweep 0 (group U (3*m)) 0 (group U m) := by
  induction m with
  | zero => exact idle _
  | succ m ih =>
    rw [Nat.mul_succ,group_add,group_add U m]
    exact ih.join (check 0 (group U 3) (by decide +kernel))

theorem pairs (q : Phase) (h : q=0 ∨ q=8 ∨ q=16) (k : Nat) :
    Sweep q (group C (2*k)) q (group C k) := by
  induction k with
  | zero => exact idle _
  | succ k ih =>
    rw [Nat.mul_succ,group_add,group_add C k]
    apply ih.join
    rcases h with rfl|rfl|rfl <;> exact check _ (group C 2) (by decide +kernel)

theorem reduce (m k : Nat) :
    Walk (stage (3*m) (2*k) true) (8*(3*m)+12*(2*k)+24) (stage m k true) := by
  have s : Sweep 0 (train (3*m) (2*k) true) 0 (train m k true) :=
    (triplets m).join ((pairs 0 (Or.inl rfl) k).join (check 0 (token E) (by decide +kernel)))
  rw [←train_size _ _ true]
  exact s.pass

theorem dead (r : Phase) (h : r=8 ∨ r=16) (m k : Nat) :
    Safe (atPhase r (train m k false)) := by
  let xs := List.replicate m U ++ (List.replicate k C ++ [G])
  have f : stream xs=train m k false := by
    simp only [xs,stream_add,train,group,stream_cons,show stream []=[] from rfl,List.append_nil]
    rfl
  rw [←f]
  apply perpetual _ (by rcases h with rfl|rfl <;> decide)
  · simp [xs]
  simp [xs]

theorem mismatch (m k : Nat) (l : m%3≠0) : Safe (stage m (2*k) true) := by
  have f : ∃ q, (q=8 ∨ q=16) ∧ Sweep 0 (group U (m%3)) q (group U 1) := by
    rcases (by omega : m%3=1 ∨ m%3=2) with h|h
    · rw [h]
      exact ⟨8,Or.inl rfl,check 0 (group U 1) (by decide +kernel)⟩
    rw [h]
    exact ⟨16,Or.inr rfl,check 0 (group U 2) (by decide +kernel)⟩
  obtain ⟨q,h,u⟩ := f
  have a : Sweep q (token E) q (token G) := by
    rcases h with rfl|rfl <;> exact check _ (token E) (by decide +kernel)
  have z : Sweep 0 (train m (2*k) true) q (train (m/3+1) k false) := by
    rw [train,train,show group U m=group U (3*(m/3))++group U (m%3) by
      rw [←group_add,show 3*(m/3)+m%3=m by omega],group_add U (m/3)]
    exact ((triplets (m/3)).join u).join ((pairs q (Or.inr h) k).join a)
  exact safe_back z.pass (dead _ h _ _)

theorem reject {d m : Nat} (l : 0<m) (r : m<2*3^d) (a : m≠3^d) :
    Safe (stage m (2^d) true) := by
  induction d generalizing m with
  | zero => simp at *;omega
  | succ d ih =>
    rw [Nat.pow_succ'] at r a
    rw [Nat.pow_succ']
    by_cases g : m%3=0
    · have z := ih (m:=m/3) (by omega) (by omega) (by omega)
      rw [show m=3*(m/3) by omega]
      exact safe_back (reduce _ _) z
    exact mismatch m _ g

def work : Nat → Nat
  | 0 => 0
  | d+1 => (8*3^(d+1)+12*2^(d+1)+24)+work d

theorem done (d : Nat) :
    Walk (stage (3^d) (2^d) true) (work d) (stage 1 1 true) := by
  induction d with
  | zero => exact ⟨rfl,by intro _ l;unfold work at l;omega⟩
  | succ d ih =>
    rw [work,Nat.pow_succ',Nat.pow_succ']
    exact (reduce _ _).compose ih

def payload := true::(List.replicate 21 false++token U++token C)
def finish := atPhase 22 payload
def index (d : Nat) := size d+work d+22

theorem last : Walk (stage 1 1 true) 22 finish := by
  have s := check 0 (token U++token C++[false,false]) (by decide +kernel)
  exact s (true::List.replicate 21 false)

theorem mark : Mark finish := ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Sieve
