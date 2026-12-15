import Rule30.QuickStopFreeVeto

/-! Every finite perturbation east of site 20 is a finite
input. Each input bit toggles one initial cell. The zero and
empty inputs give the permanently live neutral example. -/
namespace Rule30.Quick.Stop.Free.Port

def payload (w : List Bool) := seed ^^^ (Watched.pack w <<< 20)

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 143 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := -4
  data w := List.ofFn fun i : Fin (40+w.length) =>
    seedRow (payload w) (-4+↑i.val)

theorem armed (w : List Bool) : payload w%2^20=0xa5a8e := by
  rw [show 0xa5a8e=seed%2^20 by decide]
  apply Twenty.equal_mod
  intro i h
  rw [payload,Nat.testBit_xor,Nat.testBit_shiftLeft,decide_eq_false (by omega)]
  simp

theorem value (w : List Bool) (j : Nat) :
    seedRow (payload w) (21+↑j)=(seed.testBit (20+j) ^^ (w[j]?).getD false) := by
  rw [show (21:Int)+↑j=1+↑(20+j:Nat) by omega,seedRow,Decade.east,payload,Nat.testBit_xor,
    Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Watched.pack_bit]

theorem encoded (w : List Bool) : code.row w=seedRow (payload w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<code.start w from lo)]
    let j := (-4-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,seedRow,Decade.west]
    rfl
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=40+w.length := by simp only [code,List.length_ofFn]
  have s : code.start w= -4 := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,s] at h
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=21+↑j := ⟨(i-21).toNat,by omega⟩
    rw [value,List.getElem?_eq_none (by omega : w.length≤j),
      Nat.testBit_lt_two_pow (by
        exact Nat.lt_of_lt_of_le (by decide : seed<2^35)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem ready (w : List Bool) : Primed (code.row w) := by
  rw [encoded]
  exact init (armed w)

theorem literal (w : List Bool) (j : Nat) :
    code.row w (21+↑j)=(seed.testBit (20+j) ^^ (w[j]?).getD false) := by
  rw [encoded,value]

theorem empty (n : Nat) : code.row (List.replicate n false)=seedRow seed := by
  have h : Watched.pack (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,Watched.pack,ih]
  rw [encoded,payload,h]
  rfl

theorem capture (n : Nat) :
    (∀ t,run (code.row (List.replicate n false)) t 3=idle t) ∧
    (∀ k,issued (code.row (List.replicate n false)) k=false) ∧
    (∀ s : Signal,¬s.alarm.eventually (code.row (List.replicate n false))) := by
  rw [empty]
  refine ⟨seed_neutral.running.1,seed_neutral.running.2,?_⟩
  intro s h
  obtain ⟨k,e⟩ := (seed_neutral.primed.exact.2.2.1 s).mp h
  exact Bool.false_ne_true ((seed_neutral.running.2 k).symm.trans e)

theorem finite {x : Row} (a : Primed x) {n : Nat}
    (h : ∀ i : Nat,n≤i → x (21+↑i)=seed.testBit (20+i)) :
    ∃ w : List Bool,w.length=n ∧ code.row w=x := by
  let w := List.ofFn fun i : Fin n => seed.testBit (20+i.val) ^^ x (21+↑i.val)
  refine ⟨w,List.length_ofFn,?_⟩
  funext i
  by_cases m : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [(ready w).1,a.1]
  by_cases g : i<21
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j := ⟨i.toNat,by omega⟩
    have e := (ready w).2.trans a.2.symm
    have p := congrArg (fun z : Nat => z.testBit j) e
    dsimp only at p
    rw [←Agree.truncate _ _ _ (by omega),←Agree.truncate _ _ _ (by omega),
      low_bit _ (by omega),low_bit _ (by omega),move,move,
      show (1:Int)+↑j-1=↑j by omega] at p
    exact p
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=21+↑j := ⟨(i-21).toNat,by omega⟩
  rw [literal]
  by_cases b : j<n
  · simp [w,List.getElem?_eq_getElem,b]
  rw [List.getElem?_eq_none (by rw [show w.length=n from List.length_ofFn];omega),h _ (by omega)]
  simp

end Rule30.Quick.Stop.Free.Port
