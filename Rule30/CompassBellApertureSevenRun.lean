import Rule30.CompassBellApertureSevenGate

/-!
Literal arbitrary data starting at site 12. Only the initial eleven-site
header, the fixed wall and blank right background are supplied alongside
the data. The three instruction sites rewrite themselves each round.
-/
namespace Rule30.Watched.Control.Seven

def mount (w : List Bool) := [false,true,false,false,false,true,true,true,false,false,false]++w

def code : Encoding where
  left := ⟨[false,true,true,false,true,false,true,true,true,false,true,true,true,true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := mount w

def value (w : List Bool) := Watched.pack (mount w)

theorem encoded (w : List Bool) : code.row w=row (value w) := by
  funext i
  by_cases lt : i<1
  · have e : ∀ k : Fin 15, code.left.read k.val=wall 0 (-↑k.val) := by decide +kernel
    rw [Encoding.row,if_pos (show i<code.start w from lt),row,left _ _ (by omega)]
    let k : Fin 15 := ⟨(-i).toNat%15,by omega⟩
    have r : code.left.read (code.start w-i-1).toNat=code.left.read k.val := by
      unfold Period.read
      congr 1
      exact Fin.ext (show (1-i-1).toNat%15=((-i).toNat%15)%15 by omega)
    rw [r,e,wall,wall,show ((-↑k.val:Int)%15).toNat=(i%15).toNat by dsimp [k];omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<code.start w from lt),row,right,value,pack_bit]
  change (if h : (1+↑j-(1:Int)).toNat<(mount w).length then
      (mount w).get ⟨_,h⟩
    else code.right.read ((1+↑j-(1:Int)).toNat-(mount w).length))=_
  rw [show (1+↑j-(1:Int)).toNat=j by omega]
  by_cases h : j<(mount w).length
  · rw [dif_pos h,List.getElem?_eq_getElem h];rfl
  rw [dif_neg h,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  simp [code,Period.read]

theorem header (w : List Bool) : Ready (value w) := by
  have h : Match (value w) 226 11 := by
    intro i hi
    rw [value,pack_bit,mount,List.getElem?_append_left (by simp;omega)]
    exact (show ∀ j : Fin 11,
      ([false,true,false,false,false,true,true,true,false,false,false][j.val]?.getD false)=
      (226:Nat).testBit j.val by decide +kernel) ⟨i,hi⟩
  exact h.clip

theorem literal (w : List Bool) (j : Nat) :
    code.row w (12+↑j)=w[j]?.getD false := by
  rw [encoded,row,show (12:Int)+↑j=1+↑(11+j:Nat) by omega,right,value,pack_bit,mount,
    List.getElem?_append_right (by simp)]
  simp [Nat.add_sub_cancel_left]

theorem every (w : List Bool) :
    alarm.eventually (code.row w) ↔ Halts update (fun x => accept x=true) (value w) := by
  rw [encoded,exact_alarm (header w)]

def current (x : Nat) := iterateSource update x

theorem revisit {x : Nat} (h : Ready x) (k : Nat) (quiet : ∀ j<k, accept (current x j)=false) :
    Ready (current x k) ∧ Gap (row x) (7*k) (row (current x k)) := by
  induction k generalizing x with
  | zero => exact ⟨h,Gap.refl _⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := miss h (quiet 0 (by omega))
    obtain ⟨u,v⟩ := ih p (fun j l => quiet (j+1) (by omega))
    rw [show 7*(k+1)=7+7*k by omega]
    exact ⟨u,q.trans v⟩

theorem choice (w : List Bool) (k : Nat) (quiet : ∀ j<k, accept (current (value w) j)=false) :
    let s := run (code.row w) (7*k)
    let x := current (value w) k
    veto x=s 12 ∧ request x=(s 13 || s 14) ∧
    (if accept x then First s 21 else Gap s 7 (row (update x))) := by
  obtain ⟨a,b⟩ := revisit (header w) k quiet
  dsimp only
  rw [encoded,b.eq]
  refine ⟨(sites _).1,(sites _).2,?_⟩
  cases e : accept (current (value w) k)
  · exact (miss a e).2
  exact hit a e

def count : Nat → Nat → Option Nat
  | 0,x => if accept x then some 0 else none
  | n+1,x => if accept x then none
    else (count n (update x)).map (fun j => (request x).toNat+j)

def requests : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (request x).toNat+requests n (update x)

theorem counted {x k r : Nat} (h : Ready x) (c : count k x=some r) :
    requests k x=r ∧ (∀ j<k, accept (current x j)=false) ∧
    accept (current x k)=true ∧ First (row x) (7*k+21) := by
  induction k generalizing x r with
  | zero =>
    cases b : accept x <;> simp [count,b] at c
    subst r
    exact ⟨rfl,by intros;omega,b,hit h b⟩
  | succ k ih =>
    cases b : accept x <;> simp [count,b] at c
    obtain ⟨j,e,rfl⟩ := c
    obtain ⟨p,q⟩ := miss h b
    obtain ⟨u,v,z,t⟩ := ih p e
    rw [requests,u,show 7*(k+1)+21=7+(7*k+21) by omega]
    refine ⟨rfl,?_,z,q.completes t⟩
    intro j l
    cases j with
    | zero => exact b
    | succ j => exact v j (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem delayed : count 527 (226+2048*518777)=some 298 := by decide +kernel

theorem sample :
    requests 527 (226+2048*518777)=298 ∧
    First (row (226+2048*518777)) 3710 := by
  have e := counted (show Ready (226+2048*518777) by unfold Ready;decide) delayed
  exact ⟨e.1,e.2.2.2⟩

end Rule30.Watched.Control.Seven
