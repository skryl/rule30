import Rule30.TrackQuorumDFALimit

/-! Countable keys for all entry-zero CM2 schedules of the Fixed
compiler. A stamp of size at most log₂(t+1) suffices to explain
any history through date t which differs from the common limit. -/
namespace Rule30.TrackQuorum.Subset
open DoubleRelay.Bobbin
open TrackLyric.Half (large rank)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

abbrev Key := Nat × Nat × Nat
abbrev State := Option Key
abbrev Stream := Nat → Bool

def key (p : Two.CM.Table) (x y : Nat) : Key :=
  (Universal.data (Two.CM.program p),x,y)

def amount (a : Key) := 7^a.1*11^a.2.1*13^a.2.2
def signal (a : Key) := DFA.column (Track.Fixed.encoding.row (Track.Fixed.tape (amount a)))
def blank := DFA.column DFA.limit
def read : State → Stream
  | none => blank
  | some a => signal a

def size (a : Key) := max a.1 (max a.2.1 a.2.2)+1
def radius (t : Nat) := t.log2+1

theorem expand (p : Two.CM.Table) (x y : Nat) :
    signal (key p x y)=DFA.column (Half.board p x y) := by
  have a : amount (key p x y)=TrackLyric.Half.amount p x y :=
    (TrackLyric.Half.formula p x y).symm
  rw [signal,a];rfl

theorem grows {s t : Nat} (l : s≤t) : radius s≤radius t := by
  unfold radius
  by_cases h : s=0
  · rw [h];have := Nat.log2_le_self 0;omega
  have a := (Nat.log2_lt (n:=t) (by omega) (k:=t.log2+1)).mp (by omega)
  have b := (Nat.log2_lt h).mpr (Nat.lt_of_le_of_lt l a)
  omega

theorem threshold (p : Two.CM.Table) (x y t : Nat)
    (h : signal (key p x y) t≠blank t) : size (key p x y)≤radius (t+1) := by
  have v := large p x y
  have a : Half.bound (rank p x y)<t := by
    rw [expand] at h
    exact Nat.lt_of_not_ge (fun l => h (DFA.agrees p x y _ (Nat.le_refl _) t 0 (by omega)))
  have b : 2^rank p x y≤t+1 := by unfold Half.bound at a;omega
  have c := (Nat.le_log2 (show t+1≠0 by omega)).mpr b
  simp only [size,radius,key]
  omega

def cube (n : Nat) : List Key :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun x =>
    (List.range n).map fun y => (a,x,y)

def pool (n : Nat) : List State := none::(cube n).map some

def fits (n : Nat) : State → Prop
  | none => True
  | some a => size a≤n

theorem inside (a : Key) (n : Nat) : a∈cube n ↔ size a≤n := by
  obtain ⟨a,x,y⟩ := a
  simp only [cube,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,size]
  refine ⟨?_,fun e => ⟨a,by omega,x,by omega,y,by omega,rfl,rfl,rfl⟩⟩
  rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩
  omega

theorem contains (a : State) (n : Nat) : a∈pool n ↔ fits n a := by
  cases a <;> simp [pool,fits,inside]

theorem count (n : Nat) : (pool n).length=n^3+1 := by
  have a (i j : Nat) : (List.replicate i j).sum=i*j := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [pool,cube,List.length_cons,List.length_map,List.length_flatMap,List.length_range,
    List.map_const',a]
  rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]

def search : Nat → List Key
  | 0 => []
  | n+1 => search n ++ cube (n+1)

theorem available (a : Key) (n : Nat) : a∈search n ↔ size a≤n := by
  induction n with
  | zero => simp [search,size]
  | succ n ih =>
    rw [search,List.mem_append,ih,inside];omega

theorem earlier {n k : Nat} (l : k≤n) : ∃u,search n=search k++u := by
  induction l with
  | refl => exact ⟨[],by rw [List.append_nil]⟩
  | step _ ih =>
    obtain ⟨u,h⟩ := ih
    rw [search,h,List.append_assoc]
    exact ⟨_,rfl⟩

/-- Smallest cube containing a matching representative. -/
theorem lookup {a : Key} {n : Nat} {ok : Key → Bool}
    (h : ok a=true) (l : size a≤n) :
    ∃b,(search n).find? ok=some b ∧ ok b=true ∧ size b≤size a := by
  obtain ⟨u,r⟩ := earlier l
  cases g : (search (size a)).find? ok with
  | none => exact False.elim ((List.find?_eq_none.mp g) a
      ((available _ _).mpr (Nat.le_refl _)) h)
  | some b =>
    refine ⟨b,?_,List.find?_some g,(available _ _).mp (List.mem_of_find?_eq_some g)⟩
    rw [r,List.find?_append,g];rfl

end Rule30.TrackQuorum.Subset
