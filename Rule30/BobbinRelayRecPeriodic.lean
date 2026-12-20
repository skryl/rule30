import Rule30.BobbinRelayRecStock

/-!
Periodic command stock has a fixed ultimately periodic spatial exterior.
A program period of k scans and L sites gives a spatial recurrence
of memory at most L+2k. A finite prefix of variable commands is allowed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan Shadow.Control
set_option Elab.async false

def Ultimately (x : Tape) := ∃ b p, 0<p ∧ Repeats x b p

private def pack (x : Tape) (b : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 2*pack x b m+(x (b+m)).toNat

private theorem bound (x : Tape) (b m : Nat) : pack x b m<2^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have : (x (b+m)).toNat≤1 := by cases x (b+m) <;> decide
    rw [pack,Nat.pow_succ];omega

private theorem unpack {x : Tape} {b c m : Nat} (eq : pack x b m=pack x c m)
    (i : Nat) (hi : i<m) : x (b+i)=x (c+i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pack,pack] at eq
    have e : pack x b m=pack x c m ∧ x (b+m)=x (c+m) := by
      cases l : x (b+m) <;> cases r : x (c+m) <;>
        rw [l,r] at eq <;> simp [Bool.toNat] at eq <;> first | omega | exact ⟨by omega,rfl⟩
    by_cases v : i=m
    · subst i;exact e.2
    exact ih e.1 (by omega)

theorem window (x : Tape) (k p i : Nat) (lo : 2*k≤i)
    (eq : ∀ j, j≤i → i≤j+2*k → x (j+p)=x j) :
    steps x k (i+p)=steps x k i := by
  induction k generalizing i with
  | zero => exact eq _ (by omega) (by omega)
  | succ k ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    have e (j : Nat) (a : r≤j) (b : j≤r+2) :
        steps x k (j+p)=steps x k j :=
      ih j (by omega) (fun l h g => eq _ (by omega) (by omega))
    rw [steps,show 2+r+p=r+p+2 by omega,show 2+r=r+2 by omega,push,push,
      show r+p+2=r+2+p by omega,show r+p+1=r+1+p by omega,
      e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem recurrence {x : Tape} {L k : Nat} (pos : 0<L)
    (eq : ∀ i,2*k≤i → x (L+i)=steps x k i) :
    ∃ b p, 0<p ∧ b+p≤2^(L+2*k) ∧ Repeats x b p := by
  obtain ⟨b,c,lt,hi,same⟩ := Cascade.duplicate (2^(L+2*k))
    (fun b => pack x b (L+2*k)) (fun b => bound _ _ _)
  refine ⟨b,c-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lo
    by_cases early : i<b+(L+2*k)
    · have a := unpack same (i-b) (by omega)
      rw [show b+(i-b)=i by omega,show c+(i-b)=i+(c-b) by omega] at a
      exact a.symm
    have h := window x k (c-b) (i-L) (by omega)
      (fun j l r => ih j (by omega) (by omega))
    rw [←eq _ (by omega),←eq _ (by omega),show L+(i-L+(c-b))=i+(c-b) by omega,
      show L+(i-L)=i by omega] at h
    exact h

theorem periodic {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i, f (j+k+i)=f (j+i)) :
    ∃ b p, 0<p ∧ b+p≤2^(distance f j k+2*k) ∧ Repeats (stock f j) b p := by
  have e : stock f (j+k)=stock f j := equalStock (fun i => cycle i)
  apply recurrence (positive f j k pos)
  intro i hi
  rw [travel _ _ _ _ hi,e]

theorem ultimate {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i, f (j+k+i)=f (j+i)) : Ultimately (stock f 0) := by
  obtain ⟨b,p,hp,_,r⟩ := periodic pos cycle
  refine ⟨distance f 0 j+b+2*j,p,hp,?_⟩
  intro i hi
  let z := i-distance f 0 j
  have hz : b+2*j≤z := by unfold z;omega
  have e := window (stock f j) j p z (by omega) (fun m _ l => r _ (by omega))
  rw [show i=distance f 0 j+z by unfold z;omega,Nat.add_assoc,
    travel _ _ _ _ (by omega),travel _ _ _ _ (by omega),Nat.zero_add]
  exact e

theorem coexist {f g : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i, g (j+k+i)=g (j+i)) (widths : ∀ i,(f i).length=(g i).length)
    (same : ∀ i≥j,f i=g i) (a b : Bool) :
    ∃ m p, 0<p ∧ Repeats (stock g 0) m p ∧
      (∀ i≥m,row (body a b (stock f 0)) (-↑(30+i:Nat))=stock g 0 i) ∧
      ∀ i>0, row (body a b (stock f 0)) i=false := by
  obtain ⟨n,p,hp,r⟩ := ultimate pos cycle
  refine ⟨n+distance f 0 j+2*j,p,hp,r.later (by omega),?_,blank _⟩
  intro i hi
  rw [row,if_neg (by omega),show (- -↑(30+i:Nat):Int).toNat=30+i by omega,body,
    if_neg (by omega),show 30+i-30=i by omega,finitePatch widths same i (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rec
