import Rule30.SuccinctComplexAddress
import Rule30.SuccinctComplexGate

/-!
A regular enable train takes every P-th record. Its initial offset
depends only on the number of gates and the number of inputs.
The selected bits form a complete truth table in binary order.
-/
namespace Rule30.Succinct.Complex.Nor
set_option maxHeartbeats 2000000
set_option Elab.async false

def pulse (s k : Nat) := Word.join (.zeros k) (.join (.lit [true]) (.zeros (s-k-1)))

def train (n s k : Nat) := Word.join (.copies n (pulse s k)) (.zeros s)

theorem length (n s k : Nat) (l : k<s) : (train n s k).width=(n+1)*s := by
  have e : (pulse s k).width=s := by
    simp only [pulse,Word.width,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.mul_one]
    omega
  rw [train,Word.width,Word.width,e,Nat.succ_mul]
  simp [Word.zeros,Word.width]

theorem first (n s k : Nat) :
    (train (n+1) s k).expand=
      List.replicate k false ++ true :: (List.replicate (s-k-1) false ++ (train n s k).expand) := by
  rw [train,Word.expand,Word.expand,List.replicate_succ,List.flatten_cons,List.append_assoc,
    ←Word.expand,←Word.expand,pulse,Word.expand,Word.zeros_expand,Word.expand,
    Word.expand,Word.zeros_expand,List.append_assoc,List.append_assoc]
  rfl

def choose (v u : List Bool) := active (v.zip u)

theorem skip (n : Nat) (v u : List Bool) :
    choose v (List.replicate n false ++ u)=choose (v.drop n) u := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => rfl
    | cons x v =>
      rw [List.replicate_succ,List.cons_append,List.drop_succ_cons]
      exact ih v

theorem take (n s k : Nat) (l : k<s) (v : List Bool) (h : (n+1)*s≤v.length) :
    choose v (train (n+1) s k).expand=
      read v k :: choose (v.drop s) (train n s k).expand := by
  have a : k<v.length := by rw [Nat.succ_mul] at h;omega
  rw [first,skip,List.drop_eq_getElem_cons a,read,List.getElem?_eq_getElem a]
  change v[k]::choose (v.drop (k+1)) (List.replicate _ false ++ _) = _
  rw [skip,List.drop_drop,show k+1+(s-k-1)=s by omega]
  rfl

theorem all (n s k : Nat) (l : k<s) (v : List Bool) (h : n*s≤v.length) :
    choose v (train n s k).expand=
      (List.range n).map (fun j => read v (j*s+k)) := by
  induction n generalizing v with
  | zero =>
    have e : (train 0 s k).expand=List.replicate s false := by
      rw [train,Word.expand,Word.expand,List.replicate_zero,List.flatten_nil,List.nil_append,
        Word.zeros_expand]
    rw [e,←List.append_nil (List.replicate s false),skip]
    simp [choose,active]
  | succ n ih =>
    rw [take _ _ _ l _ h,List.range_succ_eq_map,List.map_cons,Nat.zero_mul,Nat.zero_add,
      ih _ (by rw [Nat.succ_mul] at h;rw [List.length_drop];omega),List.map_map]
    congr 1
    apply congrArg (fun f => (List.range n).map f)
    funext j
    simp only [Function.comp_apply,read,List.getElem?_drop,Nat.succ_mul,
      show s+(j*s+k)=j*s+s+k by omega]

def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (false :: ·) ++ (assignments n).map (true :: ·)

theorem digits (n : Nat) (v : List Bool) (h : v∈assignments n) : v.length=n := by
  induction n generalizing v with
  | zero => simp [assignments] at h;rw [h];rfl
  | succ n ih =>
    rw [assignments,List.mem_append] at h
    rcases h with e|e <;> obtain ⟨u,l,rfl⟩ := List.mem_map.mp e <;>
      rw [List.length_cons,ih _ l]

theorem order (n : Nat) : (assignments n).map value=List.range (2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [assignments,List.map_append,List.map_map,List.map_map,Nat.pow_succ,Nat.mul_two,
      List.range_add,←ih,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro x _
      simp [value]
    apply List.map_congr_left
    intro x h
    simp [value,digits _ x h]

def samples (m : Nat) (p : Program) (o : Nat) := train (2^m) (stride m p) (start m p o)
def rows (m : Nat) (p : Program) (o : Nat) := (assignments m).map (eval p o)

theorem alignment (m : Nat) (p : Program) (o : Nat) :
    (table m p o).width=(samples m p o).width := by
  rw [tableSize,samples,length _ _ _ (fits _ _ _)]

theorem sampled (m : Nat) (p : Program) (o : Nat) :
    active ((table m p o).expand.zip (samples m p o).expand)=rows m p o := by
  change choose _ (train _ _ _).expand=_
  rw [all _ _ _ (fits _ _ _) _ (by rw [Word.length,tableSize,Nat.succ_mul];omega),
    ←order,List.map_map,rows]
  apply List.map_congr_left
  intro x h
  simp only [Function.comp_apply,read,←Word.exact_lookup,←digits m x h]
  exact access x p o

end Rule30.Succinct.Complex.Nor
