import Rule30.CompassQueueFlareMillPacket

/-!
What happens with a second independent marked input? The two
endpoint marks alone already create both halting and periodic
families. A block calculation reduces all widths to five tails.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Two
set_option Elab.async false

def both (m : Nat) := suffix++(changed++(copies (m+1)++changed))
def B := suffix++[false]
def C := suffix++[true]
def P := ordinary++pair
def D : Word := [true,false,false,true,true]
def R : Word := [false,false,false,true,false]
def Z : Word := [false,false,false]
def middle : Word := Z++Z++[true,true,true]++zeros++[true,true,true]
def final : Word := zeros++[true,true,true,true]++zeros
def tail (r : Nat) := List.replicate r false++final

def Travel (v : Word) (n : Nat) (w : Word) := state v (5*n)=start w
def Batch (v : Word) (n : Nat) (w : Word) := ∀ z : Word, Travel (v++z) n (z++w)

def nextPhase (p : Fin program.size) : Fin program.size :=
  ⟨(p.val+1)%program.size,Nat.mod_lt _ program.positive⟩

def output (p : Fin program.size) : Word → Word
  | [] => []
  | b::v => (if b then program.rules p else [])++output (nextPhase p) v

def phaseAfter (p : Fin program.size) : Nat → Fin program.size
  | 0 => p
  | t+1 => phaseAfter (nextPhase p) t

def zero : Fin program.size := ⟨0,by decide⟩

variable {u v w y : Word} {m n j : Nat}

theorem walk (v z : Word) (p : Fin program.size) :
    iterateSource CTS.next (⟨p,v++z⟩ : CTS.Config program) v.length=
    ⟨phaseAfter p v.length,z++output p v⟩ := by
  induction v generalizing z p with
  | nil => simp [iterateSource,phaseAfter,output]
  | cons b v ih =>
    rw [List.length_cons,List.cons_append,iterateSource,CTS.next,output,phaseAfter]
    cases b
    · exact ih z (nextPhase p)
    change iterateSource CTS.next (⟨nextPhase p,v++z++program.rules p⟩ : CTS.Config program) v.length=_
    rw [List.append_assoc,ih,List.append_assoc];rfl

theorem batch (l : v.length=5*n) (p : phaseAfter zero (5*n)=zero)
    (e : output zero v=w) : Batch v n w := by
  intro z
  have q := walk v z zero
  rw [l,p,e] at q
  exact q

theorem Travel.thenGo (a : Travel v n w) (b : Travel w m y) : Travel v (n+m) y := by
  rw [Travel,Nat.mul_add,stateAdd,show state _ _=_ from a]
  exact b

theorem Batch.chain (a : Batch u n v) (b : Batch w m y) : Batch (u++w) (n+m) (v++y) := by
  intro z
  have f := a (w++z)
  rw [List.append_assoc w] at f
  rw [List.append_assoc u,←List.append_assoc z]
  exact f.thenGo (b _)

theorem Batch.repeat (a : Batch u 1 v) (n : Nat) : Batch (blocks u n) n (blocks v n) := by
  induction n with
  | zero =>
    intro z
    simp [blocks,Travel,state,start,iterateSource]
  | succ n ih =>
    have h := a.chain ih
    rw [Nat.add_comm 1 n] at h
    exact h

theorem slide (u v : Word) (n : Nat) :
    u++blocks (v++u) n=blocks (u++v) n++u := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,blocks,List.append_assoc v,List.append_assoc (u++v),ih]
    simp only [List.append_assoc]

theorem shape (m : Nat) :
    both m=(C++(blocks B (m+1)++C))++suffix := by
  have e : suffix++copies (m+1)=blocks B (m+1)++suffix := slide suffix [false] (m+1)
  rw [both,changed,show true::suffix=[true]++suffix by rfl]
  simp only [C,List.append_assoc]
  rw [←List.append_assoc suffix (copies (m+1)),e]
  simp only [List.append_assoc]

theorem length (m : Nat) : (both m).length=5*(m+2)+9 := by
  rw [both,List.length_append,List.length_append,List.length_append,copiesLength,
    show suffix.length=4 from rfl,show changed.length=5 from rfl]
  omega

theorem first (m : Nat) :
    Travel (both m) (m+3) (suffix++(P++(copies (m+1)++P))) := by
  have a : Batch C 1 P := batch rfl rfl rfl
  have b : Batch B 1 ordinary := batch rfl rfl rfl
  have h := (a.chain ((b.repeat (m+1)).chain a)) suffix
  rw [shape,show m+3=1+(m+1+1) by omega]
  exact h

theorem pivot (m : Nat) :
    Travel (both m) (m+6) ([true]++(copies m++(P++ordinary++P))++pair) := by
  have a : Batch (B++C) 2 (ordinary++P) := batch rfl rfl rfl
  have f := a ([false]++(copies (m+1)++P))
  have h := (first m).thenGo f
  have b : Batch [false,false,false,true,true] 1 pair := batch rfl rfl rfl
  rw [List.append_assoc [false],List.append_assoc (copies (m+1))] at h
  have g := h.thenGo (b ([true]++(copies m++(P++(ordinary++P)))))
  rw [List.append_assoc P]
  exact g

theorem rewind (m : Nat) :
    Travel (both m) (2*m+6) (([true]++P++ordinary++P)++(pair++blocks R m)) := by
  have a : [true]++copies m=blocks D m++[true] :=
    slide [true] [false,false,true,true] m
  have b : Batch D 1 R := batch rfl rfl rfl
  have h := pivot m
  rw [←List.append_assoc [true] (copies m),a,List.append_assoc (blocks D m),
    List.append_assoc (blocks D m)] at h
  have g := h.thenGo ((b.repeat m) _)
  simp only [List.append_assoc,show m+6+m=2*m+6 by omega] at g ⊢
  exact g

theorem second (m : Nat) :
    Travel (both m) (2*m+10) (blocks rowA (m+2)++middle) := by
  have b : Batch ([true]++P++ordinary++P) 4 (Z++rowA++middle) := batch rfl rfl rfl
  have h := (rewind m).thenGo (b _)
  have e : pair++blocks R m=blocks rowA m++pair := slide pair Z m
  rw [e,List.append_assoc (blocks rowA m),show pair++(Z++rowA++middle)=
      blocks rowA 2++middle by rfl,←List.append_assoc,join] at h
  exact h

theorem third (m : Nat) :
    Travel (both m) (3*m+16) (blocks Z m++final) := by
  have a : Batch rowA 1 Z := batch rfl rfl rfl
  have h := (second m).thenGo ((a.repeat (m+2)) middle)
  have b : Batch (middle++Z) 4 ([false,false,true,true,true,true]++zeros) := batch rfl rfl rfl
  rw [show blocks Z (m+2)=Z++blocks Z (m+1) by rfl,←List.append_assoc] at h
  have g := h.thenGo (b _)
  rw [show blocks Z (m+1)=blocks Z m++Z from (join Z m 1).symm,List.append_assoc,
    show 2*m+10+(m+2)+4=3*m+16 by omega] at g
  exact g

private theorem replicate_add (m n : Nat) (b : Bool) :
    List.replicate (m+n) b=List.replicate m b++List.replicate n b := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih];rfl

theorem count (m : Nat) : blocks Z m=List.replicate (3*m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blocks,ih,Nat.mul_succ,show 3*m+3=3+(3*m) by omega,replicate_add]
    rfl

theorem reduce (m : Nat) : Travel (both m) (3*m+16+3*m/5) (tail (3*m%5)) := by
  have a : Batch zeros 1 [] := batch rfl rfl rfl
  have d (k : Nat) : blocks [] k=[] ∧ blocks zeros k=List.replicate (5*k) false := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [blocks,blocks,ih.1,ih.2,Nat.mul_succ,show 5*k+5=5+5*k by omega,replicate_add]
      exact ⟨rfl,rfl⟩
  have b := (a.repeat (3*m/5)) (tail (3*m%5))
  rw [(d _).1,List.append_nil] at b
  apply Travel.thenGo _ b
  rw [(d _).2,tail,←List.append_assoc,←replicate_add,Nat.div_add_mod,←count]
  exact third m

def ends (w : Word) := Halts CTS.next CTS.halted (start w)

theorem Travel.equivalent (h : Travel u m v) : ends u ↔ ends v := by
  have a (t : Nat) : state u (5*m+t)=state v t := by
    rw [stateAdd,show state _ _=_ from h];rfl
  constructor
  · rintro ⟨t,e⟩
    have b := persists (w:=u) (j:=t) e (show t≤5*m+t by omega)
    rw [a] at b
    exact ⟨_,b⟩
  rintro ⟨t,e⟩
  exact ⟨5*m+t,by change CTS.halted (state u _);rw [a];exact e⟩

theorem cycle {w : Word} {t : Nat} (e : state w (t+10)=state w t)
    (g : ¬CTS.halted (state w t)) : ¬ends w := by
  have f (k : Nat) : state w (t+10*k)=state w t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,stateAdd _ (t+10*k),ih,←stateAdd,e]
  rintro ⟨j,b⟩
  have a := persists (w:=w) (j:=j) b (show j≤t+10*j by omega)
  rw [f] at a
  exact g a

set_option maxRecDepth 4096 in
theorem classification (m : Nat) :
    ends (both m) ↔ m%5≠0 ∧ m%5≠1 := by
  rw [(reduce m).equivalent]
  rcases show 3*m%5=0 ∨ 3*m%5=1 ∨ 3*m%5=2 ∨ 3*m%5=3 ∨ 3*m%5=4 by omega with h|h|h|h|h
  · rw [h]
    exact iff_of_false (cycle (t:=13) rfl (by unfold CTS.halted;decide +kernel)) (by omega)
  · rw [h]
    exact iff_of_true ⟨38,rfl⟩ (by omega)
  · rw [h]
    exact iff_of_true ⟨54,rfl⟩ (by omega)
  · rw [h]
    exact iff_of_false (cycle (t:=17) rfl (by unfold CTS.halted;decide +kernel)) (by omega)
  rw [h]
  exact iff_of_true ⟨42,rfl⟩ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Two
