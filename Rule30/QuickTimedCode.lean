import Rule30.QuickTimed

/-!
A unary round number, one delimiter and an arbitrary data list
specify a finite input. All timing information lies strictly to the
left of the data. The two periodic tails and the detectors are fixed.
-/
namespace Rule30.Quick.Priority.Timed

def unpack : List Bool → Nat × List Bool
  | [] => (0,[])
  | true::l => (0,l)
  | false::l => ((unpack l).1+1,(unpack l).2)

def job (n : Nat) (l : List Bool) := List.replicate n false ++ true::l

theorem unpack_job (n : Nat) (l : List Bool) : unpack (job n l)=(n,l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show job (n+1) l=false::job n l by simp [job,List.replicate_succ],unpack,ih]

def margin (n : Nat) := 7+4*(date n+1)
def span (n : Nat) (l : List Bool) := margin n+1+42*(true::l).length

def program : Encoding where
  left := ⟨[false,true],by decide⟩
  right := code.right
  start w := -↑(margin (unpack w).1)
  data w :=
    let p := unpack w
    List.ofFn fun i : Fin (span p.1 p.2) =>
      attach p.1 (flags (true::p.2)) (-↑(margin p.1)+↑i.val)

private theorem alternating (m : Nat) : program.left.read m=decide (m%2=1) := by
  have h : m%2=0 ∨ m%2=1 := by omega
  rcases h with h|h <;> simp [program,Period.read,h]

theorem width (n : Nat) (l : List Bool) :
    (program.data (job n l)).length=span n l := by simp only [program,unpack_job,List.length_ofFn]

theorem emitted (n : Nat) (l : List Bool) :
    program.row (job n l)=attach n (flags (true::l)) := by
  funext i
  have start : program.start (job n l)= -↑(margin n) := by simp only [program,unpack_job]
  rw [Encoding.row,start]
  split
  · rename_i h
    rw [alternating,attach,if_pos (by unfold margin at h;omega),
      left _ _ (by unfold margin at h;omega)]
    exact decide_eq_decide.mpr (by unfold margin at *;omega)
  change (if h : (i- -↑(margin n)).toNat<(program.data (job n l)).length then
      (program.data (job n l)).get ⟨_,h⟩ else
        program.right.read ((i- -↑(margin n)).toNat-(program.data (job n l)).length))=_
  split
  · simp only [program,unpack_job,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -(↑(margin n):Int)+↑(i- -↑(margin n)).toNat=i by omega]
  rename_i h
  rw [width,span] at h
  rw [width,span,attach,if_neg (by omega),←encoded,Encoding.row,
    if_neg (show ¬i<code.start (true::l) from show ¬i<1 by omega)]
  change code.right.read _=
    if h : (i-1).toNat<(code.data (true::l)).length then (code.data (true::l)).get ⟨_,h⟩
      else code.right.read ((i-1).toNat-(code.data (true::l)).length)
  rw [dif_neg (by rw [Priority.length];omega),Priority.length]
  congr 1
  omega

theorem separate (n : Nat) (l : List Bool) (i : Int) :
    program.row (job n l) i = if i≤ -7 then patch n i else code.row (true::l) i := by
  rw [emitted,encoded]
  rfl

theorem raw (n : Nat) (l : List Bool) (i : Nat) :
    program.row (job n l) (50+42*(i:Int))=flags l i := by
  rw [separate,if_neg (by omega),encoded,
    show (50:Int)+42*(i:Int)=↑(site (i+1)) by unfold site base;omega,input]
  simp [flags]

theorem live (l : List Bool) : First (flags (true::l)) 0 := ⟨rfl,by omega⟩

theorem active (n : Nat) (l : List Bool) (t : Nat) (ht : t≤date n)
    (i : Int) (hi : -7<i) :
    run (program.row (job n l)) t i=run (code.row (true::l)) t i := by
  rw [emitted,encoded]
  exact (intact (live l) n t).2 ht i hi

theorem ring (n : Nat) (l : List Bool) (t : Nat) :
    watch.fires (run (program.row (job n l)) t) ↔ t=date n := by
  rw [emitted]
  exact only (live l) _ _

theorem unique (n : Nat) (l : List Bool) (b : Bool) (t : Nat) :
    (answer b).fires (run (program.row (job n l)) t) ↔
      t=date n ∧ run (code.row (true::l)) (date n) 9=b := by
  rw [emitted,encoded]
  exact read (live l) n t b

theorem output (n : Nat) (l : List Bool) :
    (answer true).eventually (program.row (job n l)) ↔
      (lamp 0).fires (run (code.row (true::l)) (date n)) := by
  rw [emitted,encoded]
  exact yes (live l) n

theorem exclusive (n : Nat) (l : List Bool) :
    (answer false).eventually (program.row (job n l)) ↔
      ¬(answer true).eventually (program.row (job n l)) := by
  rw [emitted,result (live l),result (live l)];simp

theorem alternatives (n : Nat) (l : List Bool) :
    (∃ i, n≤i ∧ i<n+17 ∧ (answer true).eventually (program.row (job i l))) ∧
    (∃ j, n≤j ∧ j<n+9 ∧ ¬(answer true).eventually (program.row (job j l))) := by
  obtain ⟨⟨i,p,q,a⟩,⟨j,r,s,b⟩⟩ := (live l).live n
  refine ⟨⟨i,p,q,(output _ _).mpr ?_⟩,⟨j,r,s,fun e => b ?_⟩⟩
  · rw [encoded,show date i=21+8*i+6 by unfold date;omega]
    exact a.2.1
  have a := (output _ _).mp e
  rw [encoded,show date j=21+(8*j+6) by unfold date;omega] at a
  exact a

end Rule30.Quick.Priority.Timed
