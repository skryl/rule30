import Rule30.ForwardLoomBobbinPair

/-! Synthesis by successive improvement. The four available pairs
are enough to perform arbitrary independent actions under an
entering binary phase. All words use only the original FIFO rules. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

variable {k n : Nat} {x y u v : Tape}

def Pair.divide (p : Pair k n x y) (q : Pair k n (x++u) (y++v)) :
    Pair k n u v := by
  apply (p.reverse.product q).replace
  · simpa only [List.append_assoc,List.nil_append] using (cancelRL x k n).right u
  simpa only [List.append_assoc,List.nil_append] using (cancelRL y k n).right v

private def build (one : ∀r : Digit,Pair k n [r] [] × Pair k n [] [r]) :
    ∀r : Tape,Pair k n r [] × Pair k n [] r
  | [] => ⟨Pair.unit _ _,Pair.unit _ _⟩
  | i::t => ⟨(one i).1.product (build one t).1,(one i).2.product (build one t).2⟩

def improve (f : ∀r s,Pair k (n+1) r s) : ∀r s,Pair k n r s := by
  have ba := (f (rep d 2) (rep d 3)).rotate (Pair.ab k n) d2a d3b
  have ea : Pair k n (b++h) (a++[]) :=
    (Pair.ea _ _).replace eh (Near.refl _ _ _)
  have h0 : Pair k n h [] := ba.divide ea
  have a0 := (f (rep d 2) []).rotate h0 d2h (stay _)
  have b1 : Pair k n [] b := a0.divide (Pair.ab _ _)
  have a1 := (f [] (rep d 3)).rotate b1 (stay _) d3b
  have c0 := (f d []).rotate a0 d1a (stay _)
  have d1 : Pair k n [] d := c0.divide (Pair.cd _ _)
  have h1 := (f [] (rep d 3)).rotate a1 (stay _) d3a
  have e1 : Pair k n [] e :=
    (b1.product h1).replace (Near.refl _ _ _) eh.symm
  have d0 : Pair k n d [] := e1.divide (Pair.de _ _)
  have b0 := (f (rep d 2) []).rotate a0 d2a (stay _)
  have c1 := (f [] d).rotate a1 (stay _) d1a
  have e0 : Pair k n e [] :=
    (b0.product h0).replace eh.symm (Near.refl _ _ _)
  let single : ∀r : Digit,Pair k n [r] [] × Pair k n [] [r]
    | ⟨0,_⟩ => ⟨a0,a1⟩
    | ⟨1,_⟩ => ⟨b0,b1⟩
    | ⟨2,_⟩ => ⟨c0,c1⟩
    | ⟨3,_⟩ => ⟨d0,d1⟩
    | ⟨4,_⟩ => ⟨e0,e1⟩
  intro r s
  simpa using (build single r).1.product (build single s).2

private def levels (k : Nat) : (i j : Nat) → i+j=classBound k → ∀r s,Pair k j r s
  | 0,j,l => by
    rw [Nat.zero_add] at l
    subst j
    intro r s
    exact ⟨[],rfl,rfl,all k _ _,all k _ _⟩
  | i+1,j,l => improve (levels k i (j+1) (by omega))

def independent (k : Nat) (x y : Tape) : Pair k 0 x y :=
  levels k (classBound k) 0 rfl x y

def choose (k : Nat) (u v : Tape) := (independent k u v).word

theorem select (k : Nat) (u v : Tape) (x : Tape) (l : x.length=k) :
    act (choose k u v) (0::x)=0::act u x ∧ act (choose k u v) (1::x)=1::act v x := by
  rw [choose]
  cases independent k u v with
  | mk w i j m g =>
    change act w (0::x)=0::act u x ∧ act w (1::x)=1::act v x
    rw [act,act,i,j,m x l,g x l]
    exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Action
