import Rule30.QuickCutoffRead

/-!
A finite payload is copied literally from site 1 onward. For a
given cutoff, every site through zero is independent of the payload.
Two fixed exterior periods work for every choice of cutoff.
-/
namespace Rule30.Quick.Return.Cutoff

def margin (limit : Nat) := 5+4*(limit+2)

def code (limit : Nat) : Encoding where
  left := ⟨[false,true],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := -↑(margin limit)
  data l := List.ofFn fun i : Fin (margin limit+1+l.length) =>
    capped limit (Watched.pack l) (-↑(margin limit)+↑i.val)

private theorem left_period (limit n : Nat) :
    (code limit).left.read n=decide (n%2=1) := by
  have u : n%2=0 ∨ n%2=1 := by omega
  rcases u with u|u <;> simp [code,Period.read,u]

theorem length (limit : Nat) (l : List Bool) :
    ((code limit).data l).length=margin limit+1+l.length := by simp only [code,List.length_ofFn]

theorem encoded (limit : Nat) (l : List Bool) :
    (code limit).row l=capped limit (Watched.pack l) := by
  funext i
  rw [Encoding.row]
  change (if i< -↑(margin limit) then (code limit).left.read (-↑(margin limit)-i-1).toNat
    else if h : (i- -↑(margin limit)).toNat<((code limit).data l).length then
        ((code limit).data l).get ⟨_,h⟩
      else (code limit).right.read ((i- -↑(margin limit)).toNat-((code limit).data l).length))=_
  split
  · rename_i a
    rw [left_period,outside _ _ _ (by unfold margin at a;omega)]
    exact decide_eq_decide.mpr (by unfold margin at *;omega)
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -(↑(margin limit):Int)+↑(i- -↑(margin limit)).toNat=i by omega]
  rename_i h
  rw [length] at h
  rw [data _ _ _ (by omega),start,state,if_neg (by omega),Watched.pack_bit,
    List.getElem?_eq_none (by omega)]
  simp [code,Period.read]

theorem raw (limit : Nat) (l : List Bool) (i : Nat) :
    (code limit).row l (1+↑i)=l[i]?.getD false := by
  rw [encoded,data _ _ _ (by omega),start,Quick.right,Watched.pack_bit]

theorem same (limit x y : Nat) (i : Int) (hi : i≤0) : capped limit x i=capped limit y i := by
  rw [capped,capped]
  split
  · rfl
  rw [start,start,left _ _ hi,left _ _ hi]

def payload (x width : Nat) := List.ofFn fun i : Fin width => x.testBit i.val

theorem packed {x w : Nat} (h : x<2^w) : Watched.pack (payload x w)=x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Watched.pack_bit]
  by_cases lt : i<w
  · rw [List.getElem?_eq_getElem (by simpa only [payload,List.length_ofFn] using lt)]
    simp only [payload,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (by simp only [payload,List.length_ofFn];omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) (show w≤i by omega)))]
  rfl

theorem load (limit : Nat) {x w : Nat} (h : x<2^w) :
    (code limit).row (payload x w)=capped limit x := by rw [encoded,packed h]

theorem standard (limit x : Nat) :
    (code limit).row (payload x (x.log2+1))=capped limit x :=
  load limit (Nat.lt_log2_self)

end Rule30.Quick.Return.Cutoff
