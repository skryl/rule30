import Rule30.QuickChoice

/-!
Each candidate site is an input cell on the common period-seven
background. A high flag alters just that one cell. The spacing leaves
the first 21 ticks independent of subsequent flags.
-/
namespace Rule30.Quick.Priority

def base (k : Nat) := 42*k
def site (k : Nat) := base k + 8
def First (f : Nat → Bool) (k : Nat) := f k=true ∧ ∀ j<k, f j=false

def wire (f : Nat → Bool) : Row := fun i =>
  if 8≤i ∧ (i-8)%42=0 then f ((i-8).toNat/42) else Watched.wall 0 i

theorem input (f : Nat → Bool) (k : Nat) : wire f (site k)=f k := by
  rw [wire,if_pos (by unfold site base;omega),
      show ((↑(site k):Int)-8).toNat/42=k by unfold site base;omega]

theorem plain (f : Nat → Bool) (i : Int) (h : ∀ k : Nat, i≠↑(site k)) :
    wire f i=Watched.wall 0 i := by
  rw [wire,if_neg]
  intro p
  apply h ((i-8).toNat/42)
  unfold site base
  omega

theorem unused (k : Nat) : Watched.wall 0 (site k)=false := by
  rw [Watched.wall,show ((↑(site k):Int)%7).toNat=1 by unfold site base;omega]
  rfl

theorem changed (f g : Nat → Bool) (k : Nat) (h : ∀ j, j≠k → f j=g j)
    (i : Int) (e : i≠↑(site k)) : wire f i=wire g i := by
  rw [wire,wire]
  split
  · apply h
    unfold site base at e
    omega
  rfl

def flags (l : List Bool) (k : Nat) := l[k]?.getD false

def code : Encoding where
  left := Watched.code.left
  right := ⟨[false,true,false,false,true,true,false],by decide⟩
  start _ := 1
  data l := List.ofFn fun i : Fin (base l.length) => wire (flags l) (1+↑i.val)

theorem length (l : List Bool) : (code.data l).length=42*l.length := by
  simp [code,base]

theorem encoded (l : List Bool) : code.row l=wire (flags l) := by
  funext i
  by_cases lt : i<1
  · have e := congrFun (Watched.encoded []) i
    rw [Encoding.row,if_pos (show i<Watched.code.start [] from lt),
      Watched.row,Watched.left _ _ (by omega)] at e
    rw [Encoding.row,if_pos (show i<code.start l from lt),
      plain _ _ (by intro k;unfold site base;omega)]
    exact e
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<code.start l from lt)]
  change (if h : (1+↑j-(1:Int)).toNat<(code.data l).length then
      (code.data l).get ⟨_,h⟩ else code.right.read ((1+↑j-(1:Int)).toNat-(code.data l).length))=_
  rw [show (1+↑j-(1:Int)).toNat=j by omega]
  by_cases h : j<(code.data l).length
  · rw [dif_pos h];simp [code]
  rw [dif_neg h,length]
  rw [length] at h
  have r : code.right.read (j-42*l.length)=Watched.wall 0 (1+↑j) := by
    have q : ∀ k : Fin 7, code.right.read k.val=Watched.wall 0 (1+↑k.val) := by decide +kernel
    let k : Fin 7 := ⟨j%7,by omega⟩
    have s : code.right.read (j-42*l.length)=code.right.read k.val := by
      unfold Period.read
      congr 1
      exact Fin.ext (show (j-42*l.length)%7=(j%7)%7 by omega)
    rw [s,q,Watched.wall,Watched.wall,
        show ((1+↑k.val:Int)%7).toNat=((1+↑j:Int)%7).toNat by dsimp [k];omega]
  rw [r]
  by_cases p : ∀ k, 1+(↑j:Int)≠↑(site k)
  · exact (plain _ _ p).symm
  obtain ⟨k,eq⟩ := Classical.not_forall.mp p
  have u : 1+(↑j:Int)=↑(site k) := Classical.byContradiction eq
  have lo : l.length≤k := by unfold site base at u;omega
  rw [u,unused,input,flags,List.getElem?_eq_none lo]
  rfl

theorem raw (l : List Bool) (k : Nat) : code.row l (site k)=flags l k := by
  rw [encoded,input]

theorem alternatives (f : Nat → Bool) : (∀ i, f i=false) ∨ ∃ k, First f k := by
  by_cases h : ∀ i, f i=false
  · exact Or.inl h
  right
  obtain ⟨j,p⟩ := Classical.not_forall.mp h
  suffices ∀ n : Nat, (∀ i≤n, f i=false) ∨ ∃ k, First f k from
    (this j).resolve_left (fun q => p (q j (by omega)))
  intro n
  induction n with
  | zero =>
    cases e : f 0
    · exact Or.inl (by intro i hi;rw [show i=0 by omega,e])
    exact Or.inr ⟨0,e,by omega⟩
  | succ n ih =>
    rcases ih with m|m
    · cases e : f (n+1)
      · exact Or.inl (by
          intro i hi
          by_cases a : i=n+1
          · rw [a,e]
          exact m i (by omega))
      exact Or.inr ⟨n+1,e,fun i a => m i (by omega)⟩
    exact Or.inr m

end Rule30.Quick.Priority
