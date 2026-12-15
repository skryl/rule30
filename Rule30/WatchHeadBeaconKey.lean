import Rule30.WatchHeadBeaconParity

/-!
At the highest tap, a single write depends essentially on every
lower bit of the active word. This is a property of the encoded
words. Two encodings that differ in just one requested bit can
also differ in their intervening physical cells.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fanout (observe)

def carry (u : Word) := key (u++[false]) false

theorem complement (u : Word) (b : Bool) :
    key (u++[true]) b=(!key (u++[false]) b) := by
  let z := u++[true]
  let v := u++[false]
  have a : u.length<z.length := by simp [z]
  have d : u.length<v.length := by simp [v]
  have e : z.take u.length=v.take u.length := by simp [z,v]
  have h : z[u.length]≠v[u.length] := by simp [z,v]
  have g := opposite (model z) (model v) (b.toNat+1) _ a d e h
  rw [action _ _ _ _ a,action _ _ _ _ d,input _ _ _ _ a,input _ _ _ _ d,
    ←statusAt _ _ _ a,←statusAt _ _ _ d] at g
  simp only [key,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
  exact (show ∀ p q : Bool, p≠q → p=(!q) by decide) _ _ g

theorem lastBit (u : Word) (c : Bool) :
    key (u++[c]) false=(c ^^ carry u) := by
  cases c
  · rw [Bool.false_xor];rfl
  rw [complement,Bool.true_xor];rfl

theorem suffix (z : Word) (i t : Nat) :
    status (z.take (i+1)) i t=status z i t := by
  simp only [status,←narrow,List.getElem?_take,show i<i+1 by omega,if_true]

theorem diff (z : Word) (i t : Nat) (a : i<z.length) :
    carry (observe (z.take i) t)=(status z i t ^^ status z i (t+1)) := by
  have l : (observe (z.take (i+1)) t).length=i+1 := by
    simp [Nat.min_eq_left a]
  have h : key (observe (z.take (i+1)) t) false=status z i (t+1) := by
    rw [key,l,Nat.add_sub_cancel,status,Fanout.compose]
    exact suffix z i _
  rw [prefixAt _ _ _ a,lastBit] at h
  rw [←h]
  simp

theorem accumulated (z : Word) (i n : Nat) (a : i<z.length) :
    total (fun t => carry (observe (z.take i) t)) n=(status z i 0 ^^ status z i n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,diff _ _ _ a]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem odd (i : Nat) : cube i carry=true := by
  let z := List.replicate (i+1) false
  have h : i<z.length := by simp [z]
  rw [←tour z i (by omega),accumulated _ _ _ h,
    show status z i (2^i)=(!status z i 0) by simpa using statusFlip z i 0 h]
  cases status z i 0 <;> rfl

theorem influence (n k : Nat) (a : k<n) :
    ∃ u v : Word, u.length=k ∧ u.length+v.length+1=n ∧
      key (u++false::v) false≠key (u++true::v) false := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases b : k=n
    · subst k
      let u := List.replicate n false
      refine ⟨u,[],by simp [u],by simp [u],?_⟩
      rw [complement]
      simp
    obtain ⟨u,v,l,r,h⟩ := essential n carry (odd n) k (by omega)
    refine ⟨u,v++[false],l,by simp;omega,?_⟩
    simpa only [carry,List.append_assoc,List.cons_append] using h

theorem chooseCarry (i : Nat) (h : 0<i) (b : Bool) :
    ∃ u : Word, u.length=i ∧ carry u=b := by
  obtain ⟨u,v,l,r,d⟩ := essential i carry (odd i) 0 h
  by_cases e : carry (u++false::v)=b
  · exact ⟨_,by simp;omega,e⟩
  exact ⟨u++true::v,by simp;omega,
    (show ∀ a b c : Bool, a≠b → a≠c → b=c by decide) _ _ _ d e⟩

theorem pairedKey (u : Word) (a : Bool) :
    let z := before (u++[a])
    key z false=a ∧ key z true=(a ^^ carry u) := by
  dsimp only [key,status]
  rw [sameLength,prepare,prepare,Bool.toNat_false,instant,←lastBit]
  constructor
  · simp
  rfl

/-- Any prescribed responses to the two classifications are
possible at every width of at least two active bits. -/
theorem programmable (n : Nat) (h : 2≤n) (a b : Bool) :
    ∃ z : Word, z.length=n ∧ key z false=a ∧ key z true=b := by
  obtain ⟨u,r,e⟩ := chooseCarry (n-1) (by omega) (a ^^ b)
  have g := pairedKey u a
  dsimp only at g
  refine ⟨before (u++[a]),?_,g.1,?_⟩
  · rw [sameLength];simp;omega
  rw [g.2,e];simp

end Rule30.HeadBeacon
