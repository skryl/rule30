import Rule30.BobbinRelayRecCode

/-!
An infinite initial stock. Each requested raw bit is computed by a
finite recursion. After scanning one block the entire suffix is exactly
the stock for the remaining program. Equal-length edits of finitely
many instructions require a finite patch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan Shadow.Control
set_option Elab.async false

abbrev Program := Nat → Block

def unroll (f : Program) (j : Nat) : Nat → Tape
  | 0 => dark
  | k+1 => stage (f j) (unroll f (j+1) k)

theorem pushSame {s t : Tape} {m : Nat} (eq : ∀ i<m,s i=t i)
    (i : Nat) (hi : i<m) : push s i=push t i := through eq 1 i hi

theorem tailAt (w : Block) (s : Tape) {i : Nat} (hi : span w≤i) :
    stage w s i=push s (i-span w) := by
  have e := congrFun (upper w s) (i-span w)
  rwa [drop,Nat.add_sub_of_le hi] at e

theorem stable (f : Program) (j k m i : Nat) (lt : i<k) (le : k≤m) :
    unroll f j k i=unroll f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [unroll,unroll]
      by_cases h : i<span (f j)
      · exact lower _ _ _ h
      have l := Nat.le_of_not_gt h
      rw [tailAt _ _ l,tailAt _ _ l]
      have := cost (f j)
      exact pushSame (m:=k) (fun r hr => ih _ _ r hr (by omega)) _ (by omega)

def stock (f : Program) (j : Nat) : Tape := fun i => unroll f j (i+1) i

theorem openStock (f : Program) (j : Nat) :
    stock f j=stage (f j) (stock f (j+1)) := by
  funext i
  change unroll f j (i+1) i=_
  rw [unroll]
  by_cases h : i<span (f j)
  · exact lower _ _ _ h
  have l := Nat.le_of_not_gt h
  rw [tailAt _ _ l,tailAt _ _ l]
  have := cost (f j)
  exact pushSame (m:=i) (fun r hr =>
    (stable f (j+1) (r+1) i r (by omega) hr).symm) _ (by omega)

theorem equalStock {f g : Program} {j k : Nat} (agree : ∀ i,f (j+i)=g (k+i)) :
    stock f j=stock g k := by
  have h (d : Nat) : unroll f j d=unroll g k d := by
    induction d generalizing j k with
    | zero => rfl
    | succ d ih =>
      rw [unroll,unroll,show f j=g k from agree 0,
        ih (j:=j+1) (k:=k+1) (fun i => by
          rw [Nat.add_assoc,Nat.add_assoc,agree])]
  funext i
  exact congrFun (h (i+1)) i

def distance (f : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => span (f j)+distance f (j+1) k

theorem positive (f : Program) (j k : Nat) (hk : 0<k) : 0<distance f j k := by
  cases k with
  | zero => omega
  | succ k => rw [distance];have := cost (f j);omega

theorem travel (f : Program) (j k i : Nat) (hi : 2*k≤i) :
    stock f j (distance f j k+i)=steps (stock f (j+k)) k i := by
  induction k generalizing j i with
  | zero => simp [distance,steps]
  | succ k ih =>
    rw [distance,Nat.add_assoc,openStock f j,
        tailAt _ _ (by omega),show span (f j)+(distance f (j+1) k+i)-span (f j)=
          distance f (j+1) k+i by omega,steps]
    have h (r : Nat) (hr : 2*k≤r) :
        stock f (j+1) (distance f (j+1) k+r)=steps (stock f (j+(k+1))) k r := by
      rw [show j+(k+1)=j+1+k by omega]
      exact ih (j+1) r hr
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2 i,←Nat.add_assoc,push,push,Nat.add_assoc (distance f (j+1) k) i 2,Nat.add_assoc (distance f (j+1) k) i 1,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem fixedDistance {f g : Program} (h : ∀ i,(f i).length=(g i).length)
    (j k : Nat) : distance f j k=distance g j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [distance,distance,ih,span,span,length,length,h]

theorem finitePatch {f g : Program} (h : ∀ i,(f i).length=(g i).length)
    {k : Nat} (same : ∀ i≥k,f i=g i) (i : Nat) (hi : distance f 0 k+2*k≤i) :
    stock f 0 i=stock g 0 i := by
  have tails : stock f (0+k)=stock g (0+k) :=
    equalStock (fun r => same _ (by omega))
  rw [show i=distance f 0 k+(i-distance f 0 k) by omega,
    travel _ _ _ _ (by omega),tails]
  rw [←travel g 0 k _ (by omega),←fixedDistance h]

end Rule30.ForwardLoom.Bobbin.Relay.Rec
