import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareWindow

/-! The second operand carries a live register and an arbitrary
payload. At the comparison the data bit has completed an even number
of changes. The entire payload remains distinguishable. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

theorem destination (a b : Nat) (s d : Bool) (v : Word) (k : Nat)
    (l : k≤distance a b) :
    channel (Rule30.run (input a b s d v) (8*k)) (east b-4*↑k)
      (register true (result true d k)++store true d v k) := by
  have g := receiver k (distance a b-k) true s true d v
  rw [Nat.add_sub_of_le l] at g
  intro j
  rw [aligned,show east b-4*↑k+↑j-west a=
    12*↑(distance a b+1:Nat)-4*↑k+↑j by unfold west east distance;omega]
  exact g j

theorem even (a b : Nat) (d : Bool) : result true d (visit a b)=d := by
  rw [parity,show visit a b%2=0 by unfold visit;omega]
  cases d <;> rfl

theorem heldData (a b : Nat) (s d : Bool) (v : Word) :
    let k := visit a b
    let z := store true d v k
    channel (Rule30.run (input a b s d v) (8*k)) (east b-4*↑k)
      (register true d++z) ∧ z.length=v.length+12*k ∧
      ∀w,store true d w k=z → w=v := by
  have p := destination a b s d v (visit a b) (by unfold visit distance;omega)
  rw [even] at p
  exact ⟨p,space _ _ _ _,fun w h => retains _ _ _ _ _ h⟩

def block (x : Row) := (x 8,x 9,x 10,x 11)

private theorem tuple {x : Row} {a b c d : Bool} (p : x 8=a) (q : x 9=b)
    (r : x 10=c) (t : x 11=d) : block x=(a,b,c,d) := by rw [block,p,q,r,t]

private theorem incoming {x : Row} (s : Bool) (n : Nat) (v : Word)
    (g : channel x 8 (signal s (line (n+1) v))) :
    block x=(s,true,true,false) := tuple (g 0) (g 1) (g 2) (g 3)

private theorem firstCase (a b : Nat) (s d : Bool) (v : Word) (h : a<b) :
    block (Rule30.run (input a b s d v) (8*(visit a b+1)))=(s,true,true,false) := by
  have g := approaching a b s d v (visit a b+1) (by unfold visit distance;omega)
  rw [show (-48:Int)*↑a+8*↑(visit a b+1:Nat)=8 by unfold visit;omega] at g
  cases q : distance a b-(visit a b+1) with
  | zero => unfold distance visit at q;omega
  | succ n => rw [q] at g;exact incoming _ _ _ g

theorem together (a : Nat) (s d : Bool) (v : Word) :
    channel (Rule30.run (input a a s d v) (8*(visit a a+1))) 8
      ((s ^^ true)::false::store true d v (visit a a+1)) := by
  have g := arrivalWire (distance a a) true s true d v
  rw [show distance a a=visit a a by unfold distance visit;omega] at g
  intro j
  rw [aligned,show distance a a=visit a a by unfold distance visit;omega,
    show (8:Int)+↑j-west a=9+8*↑(visit a a+1:Nat)+↑j by unfold west visit;omega,g]

private theorem middleCase (a : Nat) (s d : Bool) (v : Word) :
    block (Rule30.run (input a a s d v) (8*(visit a a+1)))=(!s,false,d,false) := by
  have g := together a s d v
  have p := (puts true d (store true d v (visit a a))).2
  rw [store,even] at g
  generalize tail true d (store true d v (visit a a))=z at g p
  simp only [Bool.true_and,Bool.not_true,Bool.false_and] at p
  have k : (s ^^ true)=(!s) := by cases s <;> rfl
  exact tuple ((g 0).trans k) (g 1) ((g 2).trans p.1) ((g 3).trans p.2)

private theorem lastCase (a b : Nat) (s d : Bool) (v : Word) (h : b<a) :
    block (Rule30.run (input a b s d v) (8*(visit a b+1)))=(!d,true,d,false) := by
  have g := destination a b s d v (visit a b+1) (by unfold visit distance;omega)
  rw [show east b-4*↑(visit a b+1:Nat)= -1 by unfold visit east;omega,store,result,even] at g
  have c := (puts true d (store true d v (visit a b))).2
  generalize tail true d (store true d v (visit a b))=z at g c
  simp only [Bool.true_and,Bool.not_true,Bool.false_and] at c
  have k : (d ^^ true)=(!d) := by cases d <;> rfl
  exact tuple ((g 9).trans k) (g 10) ((g 11).trans c.1) ((g 12).trans c.2)

theorem route (a b : Nat) (s d : Bool) (v : Word) :
    block (Rule30.run (input a b s d v) (8*visit a b+8))=
      if a<b then (s,true,true,false) else
        if a=b then (!s,false,d,false) else (!d,true,d,false) := by
  rw [←Nat.mul_succ]
  rcases Nat.lt_trichotomy a b with h|h|h
  · rw [if_pos h];exact firstCase _ _ _ _ _ h
  · subst b;rw [if_neg (Nat.lt_irrefl _),if_pos rfl];exact middleCase _ _ _ _
  rw [if_neg (by omega : ¬a<b),if_neg (by omega : a≠b)]
  exact lastCase _ _ _ _ _ h

end Rule30.WriteChain.Strip.Head.Train.Compare
