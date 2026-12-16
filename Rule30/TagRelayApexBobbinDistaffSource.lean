import Rule30.TagRelayApexBobbinSource

/-! An unbounded Bobbin input. The P record writes a new high behind
every remaining B record. Both parts of the input count real highs. -/
namespace Rule30.TagRelay.Apex.Bobbin.Distaff
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source B P copies zeros)
open ForwardLoom.Bobbin.Fifo (State Tape Digit scan phase pop read children)
open Source (date pops)
set_option Elab.async false

def input (r s : Nat) : Word := copies B r ++ P ++ copies B s
def digit (b : Bool) : Digit := if b then 4 else 2
def Valid (r s : Nat) (b : Bool) := phase r=digit b ∧ phase (r+s)=0
def threes (m : Nat) : Tape := List.replicate m 3
def pending (q n : Nat) (tail : Tape) : State := ⟨phase q,threes n++tail⟩
def old (s : Nat) : Tape := 0::threes s
def fresh (b : Bool) : State := ⟨0,[digit b]⟩

theorem large (u v : Nat) (b : Bool) :
    Valid (5*u+(if b then 4 else 2)) (5*v+(if b then 1 else 3)) b := by
  cases b <;> constructor <;> apply Fin.ext <;> simp [phase,digit] <;> omega

theorem length (r s : Nat) : (input r s).length=5*(r+s+1) := by
  simp only [input,List.length_append,copies.length]
  change 5*r+5+5*s=_
  omega

theorem start (r s : Nat) : scan 0 (input r s)=pending 0 r (old s) := by
  have a (n : Nat) (w : Word) :
      scan 0 (copies B n++w)=ForwardLoom.Bobbin.Fifo.pre (threes n) (scan 0 w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,List.append_assoc,scan.append]
      change ForwardLoom.Bobbin.Fifo.pre [3] (scan 0 (copies B n++w))=_
      rw [ih];unfold threes;rw [List.replicate_succ]
      rfl
  have u : scan 0 (copies B s)=⟨0,threes s⟩ := by
    have h := a s []
    rw [List.append_nil] at h
    rw [h]
    simp [ForwardLoom.Bobbin.Fifo.pre,scan]
  rw [input,List.append_assoc,a,scan.append]
  change ForwardLoom.Bobbin.Fifo.pre _ (ForwardLoom.Bobbin.Fifo.pre [0] (scan 0 (copies B s)))=_
  rw [u]
  rfl

/-- The raw tape after one complete sweep has one surviving high. -/
theorem first (r s : Nat) :
    line source (input r s) (5*(r+s+1))=zeros r++P++zeros s := by
  have c (n : Nat) : children (threes n)=zeros n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [threes,List.replicate_succ,children,List.flatMap_cons]
      change [false]++children (threes n)=_
      rw [ih]
      rfl
  have a := ForwardLoom.Bobbin.Fifo.produced (input r s) 0
  change line source _ (0+(input r s).length)=children (scan 0 (input r s)).ones at a
  rw [Nat.zero_add,length,start] at a
  rw [a]
  change children (threes r++0::threes s)=_
  rw [children,List.flatMap_append,List.flatMap_cons]
  change children (threes r)++(P++children (threes s))=_
  rw [c,c,List.append_assoc]

theorem add (a : State) (m n : Nat) : pops a (m+n)=pops (pops a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,pops,ih,pops]

theorem wait (q k n : Nat) (tail : Tape) :
    pops (pending q (k+n) tail) k=pending (q+k) n tail := by
  induction k generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih =>
    rw [Nat.succ_add,show k+1=1+k by omega,add]
    have u : pop (pending q (k+n+1) tail)=pending (q+1) (k+n) tail := by
      rw [pending,threes,List.replicate_succ,pending,phase.add,pop,List.cons_append]
      simp [ForwardLoom.Bobbin.Fifo.next,ForwardLoom.Bobbin.Fifo.put,threes]
    change pops (pop (pending q (k+n+1) tail)) k=_
    rw [u,ih,show q+1+k=q+(1+k) by omega]

variable {r s : Nat} {b : Bool}

theorem earlier (k n s : Nat) :
    read (input (k+n) s) (date (input (k+n) s) k)=pending k n (old s) := by
  rw [Source.current,start,wait,Nat.zero_add]

theorem written (h : phase r=digit b) (s : Nat) :
    pops (pending 0 r (old s)) (r+1)=pending r s [digit b] := by
  rw [pops,show pops (pending 0 r (old s)) r=_ from wait 0 r 0 _,Nat.zero_add,pop]
  change (⟨phase r,threes s++[phase r]⟩ : State)=_
  rw [pending,h]

theorem later (h : phase r=digit b) (k n : Nat) :
    read (input r (k+n)) (date (input r (k+n)) (r+1+k))=pending (r+k) n [digit b] := by
  rw [Source.current,start,add _ (r+1),written h,wait]

theorem beforeTail (h : Valid r s b) :
    pops (scan 0 (input r s)) (r+1+s)=fresh b := by
  rw [start,add _ (r+1),written h.1,show pops (pending r s [digit b]) s=_ from wait r s 0 _,pending,h.2]
  rfl

theorem tail (h : Valid r s b) (k : Nat) :
    read (input r s) (date (input r s) (r+1+s+k))=pops (fresh b) k := by
  rw [Source.current,add _ (r+1+s),beforeTail h]

theorem two (m : Nat) :
    pops (fresh false) (2*m)=fresh false ∧
    pops (fresh false) (2*m+1)=⟨0,[1]⟩ := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,add _ (2*m) 2,add _ (2*m) 3,ih.1]
    exact ⟨rfl,rfl⟩

theorem earlyLive (b : Bool) (j : Fin 5) : (pops (fresh b) j.val).ones≠[] := by
  decide +revert +kernel

theorem exhausted (h : Valid r s b) (k : Nat) :
    (pops (scan 0 (input r s)) k).ones=[] ↔ b=true ∧ r+1+s+5≤k := by
  by_cases a : k≤r
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [←Source.current,earlier,pending,old]
    simp;omega
  by_cases d : k≤r+1+s
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1≤k by omega)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j≤s by omega)
    rw [←Source.current,later h.1,pending]
    simp;omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1+s≤k by omega)
  rw [add _ (r+1+s),beforeTail h]
  by_cases v : j<5
  · exact iff_of_false (earlyLive b ⟨j,v⟩) (by omega)
  cases b with
  | false =>
    have a : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
    rcases a with e|e <;> rw [e] <;> simp only [(two (j/2)).1,(two (j/2)).2] <;> simp [fresh]
  | true =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤j by omega)
    have e : pops (fresh true) (5+m)=⟨2,[]⟩ := by
      clear d a v
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.add_succ,pops,ih];rfl
    rw [e]
    simp

theorem halt (h : Valid r s b) : (∃t,line source (input r s) t=[]) ↔ b=true := by
  rw [Source.halt]
  constructor
  · rintro ⟨k,e⟩
    exact ((exhausted h k).mp e).1
  exact fun e => ⟨_,(exhausted h _).mpr ⟨e,Nat.le_refl _⟩⟩

end Rule30.TagRelay.Apex.Bobbin.Distaff
