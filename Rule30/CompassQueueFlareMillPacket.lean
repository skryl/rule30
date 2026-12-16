import Rule30.CompassQueueFlareMill

/-!
The phase-four command conditionally emits the word 10. Its presence
changes the queue length by two. At each intermediate rotation we
locate that same pair among the writes and in the current queue.
Removing only the optional word restores the productive state.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
set_option Elab.async false

def pair : Word := [true,false]
def packed (n r : Nat) (u : Word) := suffix++(copies (n+1-r)++(u++copies r))
def pending (n r : Nat) := packed n r pair
def head (k : Nat) := 5*k+4
def position (n r : Nat) := index (n+1-r)
def dropPair (n r : Nat) (s : CTS.Config program) : CTS.Config program :=
  ⟨s.phase,s.tape.take (position n r)++s.tape.drop (position n r+2)⟩

variable {n i j k r : Nat}

theorem copiesJoin (n r : Nat) : copies n++copies r=copies (n+r) := join ..

theorem copiesLength (n : Nat) : (copies n).length=5*n := blockLength ..

theorem emptySlot (l : r≤n+1) : packed n r []=live n := by
  rw [packed,List.nil_append,copiesJoin,Nat.sub_add_cancel l,liveEq]

theorem fullLength (l : r≤n+1) : (pending n r).length=(live n).length+2 := by
  rw [pending,packed,live,length,List.length_append,List.length_append,List.length_append,
    copiesLength,copiesLength,show suffix.length=4 from rfl,show pair.length=2 from rfl]
  omega

theorem erase (l : r≤n+1) : dropPair n r (start (pending n r))=start (live n) := by
  have e : (suffix++copies (n+1-r)).length=position n r := by
    rw [List.length_append,copiesLength];rfl
  have q : pending n r=(suffix++copies (n+1-r))++(pair++copies r) := by
    rw [pending,packed,List.append_assoc]
  rw [q,dropPair,start,CTS.initial]
  dsimp only
  rw [←e,List.take_left,←List.drop_drop,List.drop_left,←emptySlot l]
  change start ((suffix++copies (n+1-r))++copies r)=_
  rw [List.append_assoc];rfl

theorem stateAdd (w : Word) (u v : Nat) : state w (u+v)=iterateSource CTS.next (state w u) v := add ..

theorem leading (h : i≤n) (l : j≤i) :
    state (input n i) (5*j)=start (input n (i-j)) := by
  have p := rotate j (
    copies (i-j+1)++(changed++copies (n-i)))
  have a : copies j++(copies (i-j+1)++(changed++copies (n-i)))=false::input n i := by
    rw [←List.append_assoc,copiesJoin,show j+(i-j+1)=i+1 by omega,
      input,queue,if_pos h,List.append_assoc]
    rfl
  have b : copies (i-j+1)++(changed++copies (n-i))++copies j=false::input n (i-j) := by
    rw [List.append_assoc,List.append_assoc,copiesJoin,show n-i+j=n-(i-j) by omega,
      input,queue,if_pos (by omega),List.append_assoc]
    rfl
  rw [a,b] at p
  have u := p.after 1
  rw [shift] at u
  exact u.trans (shift _ 0)

theorem atOperand (h : i≤n) :
    state (input n i) (5*i)=start (input n 0) := by
  rw [leading h (Nat.le_refl _),Nat.sub_self]

private theorem once (v : Word) (b : Bool) :
    state (suffix++(b::v)) 5=start (v++(ordinary++if b then pair else [])) := by
  cases b <;> simp [state,start,CTS.initial,iterateSource,CTS.next,
    program,suffix,ordinary,pair,List.append_assoc] <;> exact ⟨rfl,rfl⟩

theorem born (h : i≤n) : state (input n i) (5*(i+1))=start (pending n 0) := by
  rw [Nat.mul_succ,stateAdd,atOperand h]
  have q : input n 0=suffix++(true::(suffix++copies n)) := by
    rw [input,queue,if_pos (Nat.zero_le _),Nat.sub_zero];rfl
  change state (input n 0) 5=_
  rw [q,once,List.append_assoc,pending,packed,Nat.sub_zero]
  have u : copies (n+1)=copies n++ordinary := (copiesJoin n 1).symm
  rw [u,List.append_assoc]
  rfl

theorem roll (l : r<n+1) : state (pending n r) 5=start (pending n (r+1)) := by
  have a : pending n r=suffix++(false::(suffix++(copies (n-r)++(pair++copies r)))) := by
    rw [pending,packed,show n+1-r=n-r+1 by omega];rfl
  rw [a,once,pending,packed,show n+1-(r+1)=n-r by omega]
  have u : copies (r+1)=copies r++ordinary := (copiesJoin r 1).symm
  rw [u]
  simp [List.append_assoc]

theorem moving (h : i≤n) (l : r≤n+1) :
    state (input n i) (5*(i+1+r))=start (pending n r) := by
  induction r with
  | zero => exact born h
  | succ r ih =>
    rw [←Nat.add_assoc,Nat.mul_succ,stateAdd,ih (by omega)]
    exact roll (by omega)

theorem departure (h : i≤n) :
    (state (input n i) (head i)).tape.head?=some true ∧ emitted (input n i) (head i)=pair := by
  rw [emitted,head,stateAdd,atOperand h,input,queue,if_pos (Nat.zero_le _)]
  exact ⟨rfl,rfl⟩

theorem arrival (h : i≤n) :
    let k := i+1+(n+1)
    let w := input n i
    (state w (5*k)).tape=suffix++(pair++copies (n+1)) ∧
    (state w (head k)).tape.head?=some true ∧ emitted w (head k)=pair := by
  dsimp only
  rw [emitted,head,stateAdd,moving h (Nat.le_refl _),pending,packed,Nat.sub_self]
  exact ⟨rfl,rfl,rfl⟩

theorem produced (h : i≤n) (l : r≤n+1) :
    let w := input n i
    let j := 5*(i+1+r)
    let z := position n r
    j+z=w.length+5*(i+1) ∧
    (state w j).tape.drop z=pair++copies r ∧
    (writes w j).drop (5*(i+1))=pair++copies r := by
  have a : 5*(i+1+r)+position n r=(input n i).length+5*(i+1) := by
    rw [length,position,index];omega
  have p : (state (input n i) (5*(i+1+r))).tape.drop (position n r)=pair++copies r := by
    rw [moving h l,pending,packed,←List.append_assoc]
    have e : (suffix++copies (n+1-r)).length=position n r := by
      rw [List.length_append,copiesLength];rfl
    rw [←e,start,CTS.initial]
    exact List.drop_left
  refine ⟨a,p,?_⟩
  rw [accounting,List.drop_drop,a,←List.drop_drop,List.drop_left] at p
  exact p

theorem packet (h : i≤n) (l : r≤n+1) :
    let w := input n i
    let j := 5*(i+1+r)
    (state w j).tape=pending n r ∧ (state w j).tape.length=(live n).length+2 ∧
    (writes w j).drop (5*(i+1))=pair++copies r ∧
    dropPair n r (state w j)=start (live n) := by
  dsimp only
  rw [moving h l]
  exact ⟨rfl,fullLength l,(produced h l).2.2,erase l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
