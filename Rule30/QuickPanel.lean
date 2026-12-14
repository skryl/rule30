import Rule30.QuickRequest
import Rule30.QuickTriple

/-!
A single finite binary input has requests at its even indices
and data at its odd indices. Both exterior periods and the fixed
detector are independent of the input.
-/
namespace Rule30.Quick.Priority

def commands (l : List Bool) (n : Nat) := flags l (2*n)
def data (l : List Bool) : Nat → Bool
  | 0 => true
  | i+1 => flags l (2*i+1)

theorem pilot (l : List Bool) : First (data l) 0 := ⟨rfl,by omega⟩

def batch (l : List Bool) := connect (commands l) (data l)
def extent (l : List Bool) := 42*(l.length+1)

def panel : Encoding where
  left := code.left
  right := code.right
  start l := 1-↑(extent l)
  data l := List.ofFn fun i : Fin (2*extent l) => batch l (1-↑(extent l)+↑i.val)

private theorem outside (l : List Bool) (i : Int) (hi : i≤ -↑(extent l) ∨ ↑(extent l)<i) :
    batch l i=code.row [] i := by
  rw [encoded,batch,connect]
  have a : wire (data l) i=wire (flags []) i := by
    rw [wire,wire]
    split
    · rename_i u
      have e : 0<(i-8).toNat/42 := by unfold extent at hi;omega
      obtain ⟨j,hj⟩ : ∃ j : Nat,(i-8).toNat/42=j+1 := ⟨(i-8).toNat/42-1,by omega⟩
      rw [hj,data]
      have m : l.length≤2*j+1 := by unfold extent at hi;omega
      simp [flags,List.getElem?_eq_none m]
    rfl
  rw [a]
  split
  · rename_i b
    have m : l.length≤2*((-34-i).toNat/8) := by unfold extent at hi;omega
    simp [commands,flags,List.getElem?_eq_none m]
  rfl

theorem compiled (l : List Bool) : panel.row l=batch l := by
  funext i
  rw [Encoding.row]
  change (if i<1-↑(extent l) then code.left.read (1-↑(extent l)-i-1).toNat else
    if h : (i-(1-↑(extent l))).toNat<(panel.data l).length then
      (panel.data l).get ⟨_,h⟩ else
        code.right.read ((i-(1-↑(extent l))).toNat-(panel.data l).length))=_
  have len : (panel.data l).length=2*extent l := by simp only [panel,List.length_ofFn]
  split
  · rename_i a
    rw [outside _ _ (Or.inl (by omega)),Encoding.row,if_pos (show i<code.start [] from
      show i<1 by omega)]
    unfold Period.read
    congr 1
    exact Fin.ext (show (1-(↑(extent l):Int)-i-1).toNat%7=(1-i-1).toNat%7 by unfold extent at *;omega)
  split
  · rename_i u
    simp only [panel,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (1:Int)-↑(extent l)+↑(i-(1-↑(extent l))).toNat=i by omega]
  rename_i u
  rw [len] at u
  rw [len,outside _ _ (Or.inr (by omega)),Encoding.row,
    if_neg (show ¬i<code.start [] from show ¬i<1 by omega)]
  change code.right.read _=
    if h : (i-1).toNat<(code.data []).length then (code.data []).get ⟨_,h⟩
      else code.right.read ((i-1).toNat-(code.data []).length)
  have z : (code.data []).length=0 := by rw [length];rfl
  rw [dif_neg (by omega),z]
  unfold Period.read
  congr 1
  exact Fin.ext (show ((i-(1-(↑(extent l):Int))).toNat-2*extent l)%7=((i-1).toNat-0)%7 by
    unfold extent at *;omega)

theorem addresses (l : List Bool) (n : Nat) :
    (panel.row l (request n) ^^ Watched.wall 0 (request n))=flags l (2*n) ∧
    panel.row l (site (n+1))=flags l (2*n+1) := by
  rw [compiled,batch,request_bit,payload,plain _ _ (by intro j;unfold request date;omega)]
  simp [commands,data]
  cases Watched.wall 0 (request n) <;> cases flags l (2*n) <;> rfl

theorem arrival (l : List Bool) (n : Nat) :
    FirstAt watch (panel.row l) (date n) ↔ First (commands l) n := by
  rw [compiled,batch]
  exact at_date (pilot l) _ n

theorem waiting (l : List Bool) :
    watch.eventually (panel.row l) ↔ ∃ n, flags l (2*n)=true := by
  rw [compiled,batch]
  exact responds (pilot l) _

theorem reply (l : List Bool) {n : Nat} (a : First (commands l) n) :
    FirstAt watch (panel.row l) (date n) ∧
      (∀ b : Bool, FirstAt (answer b) (panel.row l) (date n) ↔
        run (wire (data l)) (date n) 9=b) ∧
      (∀ t≤date n, ∀ i : Int, -7<i → run (panel.row l) t i=run (wire (data l)) t i) := by
  rw [compiled,batch]
  exact a.asked (pilot l)

def query (n : Nat) (l : List Bool) : List Bool :=
  List.ofFn fun i : Fin (2*(n+l.length+1)) =>
    if i.val%2=0 then call n (i.val/2) else flags l (i.val/2)

theorem query_call (n : Nat) (l : List Bool) : commands (query n l)=call n := by
  funext i
  rw [commands,flags]
  by_cases h : 2*i<(query n l).length
  · rw [List.getElem?_eq_getElem h]
    simp only [query,List.getElem_ofFn,Option.getD_some,
      show 2*i%2=0 by omega,if_true,show 2*i/2=i by omega]
  rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
  simp only [query,List.length_ofFn] at h
  exact (decide_eq_false (show ¬i=n by omega)).symm

theorem query_data (n : Nat) (l : List Bool) : data (query n l)=flags (true::l) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [data,flags,flags,List.getElem?_cons_succ]
    by_cases h : 2*i+1<(query n l).length
    · rw [List.getElem?_eq_getElem h]
      simp only [query,List.getElem_ofFn,Option.getD_some,
        show (2*i+1)%2≠0 by omega,if_false,show (2*i+1)/2=i by omega]
      rfl
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp only [query,List.length_ofFn] at h
    rw [List.getElem?_eq_none (by omega)]

theorem wired (l : List Bool) (n : Nat) :
    panel.row (query n l)=connect (call n) (flags (true::l)) := by
  rw [compiled,batch,query_call,query_data]

theorem fetch (l : List Bool) (n : Nat) :
    FirstAt watch (panel.row (query n l)) (date n) ∧
      (∀ b : Bool, FirstAt (answer b) (panel.row (query n l)) (date n) ↔
        run (code.row (true::l)) (date n) 9=b) ∧
      (∀ t≤date n, ∀ i : Int, -7<i →
        run (panel.row (query n l)) t i=run (code.row (true::l)) t i) := by
  rw [wired,encoded]
  exact (one n).asked ⟨rfl,by omega⟩

theorem either_value (l : List Bool) (n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ FirstAt (answer true) (panel.row (query i l)) (date i)) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ FirstAt (answer false) (panel.row (query i l)) (date i)) := by
  simp only [wired]
  exact First.both ⟨rfl,by omega⟩ n

end Rule30.Quick.Priority
