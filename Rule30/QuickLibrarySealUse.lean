import Rule30.QuickLibrarySealSite

/-!
The just written physical bit reappears in the next pair of operands.
The next write is to the other record. The following XOR and conditional
transfer use these two consecutive writes. Only the write to the
selected record is guaranteed to survive in every mode.
-/
namespace Rule30.Quick.Seven.Library.Seal

def address (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) := (load y r n t s m).1

def result (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) :=
  choose (address y r n t s m) (written y r n t s m)

variable {y : Row} {r : Int} {n t : Nat} {s : Keys} {on : Bool}

theorem Acts.write (g : Acts y r n t s on) (m : Nat) :
    let a := address y r n t s m
    (written y r n t s m).1=(!a) ∧ result y r n t s m=(!choose a (load y r n t s m)) ∧
    choose (!a) (written y r n t s m)=choose (!a) (load y r n t s m) := by
  have h (x : Bits) : (flip x).1=(!x.1) ∧ choose x.1 (flip x)=(!choose x.1 x) ∧
      choose (!x.1) (flip x)=choose (!x.1) x := by rcases x with ⟨a,b,c⟩; decide +revert
  dsimp only [address,result]
  rw [g.store]
  exact h _

theorem Acts.discard (g : Acts y r n t s false) (m : Nat) :
    load y r n t s (m+1)=load y r n t s m ∧
    choose (address y r n t s m) (load y r n t s (m+1))=(!result y r n t s m) := by
  have a : load y r n t s (m+1)=load y r n t s m := g.reload m
  exact ⟨a,by rw [a,(g.write m).2.1,Bool.not_not]⟩

private theorem selected (m : Mode) (x : Bits) :
    (m.commit x).1=(!x.1) ∧ choose x.1 (m.commit x)=choose x.1 (flip x) := by
  rcases x with ⟨a,b,c⟩
  cases m <;> decide +revert

theorem Acts.reuse (g : Acts y r n t s true) (m : Nat) :
    let a := address y r n t s m
    address y r n t s (m+1)=(!a) ∧
    choose a (load y r n t s (m+1))=result y r n t s m ∧
    choose a (written y r n t s (m+1))=result y r n t s m := by
  have a : address y r n t s (m+1)=(!address y r n t s m) := by
    unfold address
    rw [g.reload,if_pos rfl]
    exact (selected _ _).1
  have b : choose (address y r n t s m) (load y r n t s (m+1))=result y r n t s m := by
    unfold result address
    rw [g.reload,if_pos rfl,g.store]
    exact (selected _ _).2
  have c := (g.write (m+1)).2.2
  rw [a,Bool.not_not,b] at c
  exact ⟨a,b,c⟩

private theorem pair (a : Bool) (x : Bits) :
    (mix x).2.2=(choose (!a) x ^^ choose a x) ∧
    (x.1=(!a) → (branch x).2.2=(choose a x ^^ ((!a) && choose (!a) x))) := by
  rcases x with ⟨u,v,w⟩
  decide +revert

theorem Acts.consecutive (g : Acts y r n t s true) (m : Nat) :
    let a := address y r n t s (m+1)
    let p := result y r n t s m
    let q := result y r n t s (m+1)
    (mixed y r n t s (m+1)).2.2=(p ^^ q) ∧
    (tested y r n t s (m+1)).2.2=(q ^^ ((!a) && p)) := by
  obtain ⟨a,_,c⟩ := g.reuse m
  have b := pair (address y r n t s (m+1)) (written y r n t s (m+1))
  have d : choose (!address y r n t s (m+1)) (written y r n t s (m+1))=result y r n t s m := by
    rw [a,Bool.not_not,c]
  rw [d] at b
  dsimp only
  rw [g.use,g.select]
  exact ⟨b.1,b.2 (g.write (m+1)).1⟩

theorem Acts.four (g : Acts y r n t s on) (m : Nat) : load y r n t s (m+4)=load y r n t s m := by
  have h (a : Mode) (x : Bits) : a.commit (a.commit (a.commit (a.commit x)))=x := by
    rcases x with ⟨u,v,w⟩; cases a <;> decide +revert
  rw [show m+4=m+1+1+1+1 by omega,g.reload,g.reload,g.reload,g.reload]
  cases on <;> simp [h]

/-- One more tick uses both members of the addressed pair to drive the
next lower ray, regardless of any data there. -/
theorem Acts.outgoing (g : Acts y r n t s true) (m : Nat) :
    let k := start n t (m+1)+(times s).write
    Braid.moving y (k+1) (r-3)=(Braid.moving y k (r-3) ^^
      (result y r n t s m || result y r n t s (m+1))) := by
  have e (a : Bool) (x : Bits) : (x.2.2 || x.2.1)=(choose (!a) x || choose a x) := by
    rcases x with ⟨u,v,w⟩; decide +revert
  have b := e (address y r n t s (m+1)) (written y r n t s (m+1))
  have z : choose (!address y r n t s (m+1)) (written y r n t s (m+1))=result y r n t s m := by
    rw [(g.reuse m).1,Bool.not_not,(g.reuse m).2.2]
  rw [z] at b
  dsimp only
  rw [Braid.moving_step,show r-3+1=r-2 by omega,show r-3+2=r-1 by omega]
  exact congrArg (Bool.xor _) b

end Rule30.Quick.Seven.Library.Seal
