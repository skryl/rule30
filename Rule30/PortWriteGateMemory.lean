import Rule30.PortWriteGateChoice

/-!
An earlier configuration of the register can be recovered from a
later one, independent of the number of intervening active gates.
The same configuration also returns literally in the original row.
-/
namespace Rule30.PortWrite.Gate

variable {v : Bits} {m : Nat}

theorem advanceByRounds (v : Bits) (k n : Nat) :
    station v (k+n)=move (station v k) (14*n) (2*n) := by
  rw [station,station,move_add,Nat.mul_add,Nat.mul_add]

theorem coast_record (v : Bits) (k n : Nat) :
    suffix (record v (k+n)) (16*n)=coast (record v k) (14*n) := by
  rw [← (stage v (k+n)).2,advanceByRounds,show 16*n=2*n+14*n by omega,
    context,(stage v k).2]

theorem bounded (h : limit v m) (k : Nat) : limit (record v k) (m+16*k) := by
  have a : limit (read (row v)) m := by rw [row,start,loaded];exact h
  rw [← (stage v k).2,station,show 16*k=2*k+14*k by omega]
  exact a.moving _ _

theorem rewind (h : limit v m) (k n : Nat) :
    decode (suffix (record v (k+n)) (16*n)) (m+16*k) (14*n)=record v k := by
  rw [coast_record,(bounded h k).restored]

theorem reset (h : limit v m) (k n j : Nat) :
    let t := n*HeadBoundary.power (m+16*k)
    run (row v) (14*k+t) (↑j+1-↑(2*k:Nat)+↑t)=record v k j := by
  have a := bounded h k
  rw [← (stage v k).2] at a
  have b := a.recur n j
  rw [(stage v k).2,station,run_move] at b
  dsimp only
  rw [← b]
  congr 1
  omega

theorem grows (h : limit v (m+1)) (e : v m=true) (k : Nat) :
    record v k (16*k+m)=true := by
  have keep (t : Nat) : coast v t m=true := by
    induction t with
    | zero => exact e
    | succ t ih =>
      rw [coast,flow,ih,h.coasting t _ (by omega),h.coasting t _ (by omega)]
      rfl
  have a := congrFun (coast_record v 0 k) m
  rw [Nat.zero_add,suffix,show record v 0=v by rfl,keep] at a
  exact a

def header (r s t : Bool) : List Bool := [r,true,true,true,true,true,s,false,t]

theorem encoded (r s t : Bool) (w : List Bool) :
    blankPad (header r s t ++ w)=input r s t (blankPad w) := by
  funext i
  have e : (header r s t).length=9 := rfl
  rw [blankPad,input]
  split
  · rename_i hi
    rw [List.getElem?_append_left (by omega)]
    have same (j : Fin 9) (u v z : Bool) :
        (header u v z)[j.val]?.getD false=
          (0x3e+u.toNat+64*v.toNat+256*z.toNat).testBit j.val := by
      decide +revert +kernel
    exact same ⟨i,hi⟩ _ _ _
  rw [List.getElem?_append_right (by omega),e]
  rfl

theorem machine :
    ∃ e : Encoding, ∀ (r s t : Bool) (w : List Bool),
      let v := input r s t (blankPad w)
      e.row (header r s t ++ w) = row v ∧ Ready v ∧
      limit v (9+w.length) ∧
      (∀ k, read (station v k)=record v k) ∧
      (∀ k, record v (k+1) 0=operation (record v k 0) (record v k 6) (record v k 8)) ∧
      (∀ k n, decode (suffix (record v (k+n)) (16*n))
         (9+w.length+16*k) (14*n) = record v k) := by
  obtain ⟨a,b,hb,_,h⟩ := cyclic.fixed (by decide)
  refine ⟨box program a b hb,fun r s t w => ?_⟩
  dsimp only
  have u := (entry r s t (blankPad w)).1
  have l : limit (input r s t (blankPad w)) (9+w.length) := by
    rw [←encoded]
    have x := limit.pad (header r s t ++ w)
    rw [List.length_append,show (header r s t).length=9 by rfl] at x
    exact x
  rw [h,encoded]
  exact ⟨rfl,u,l,fun k => (stage _ k).2,u.logic,rewind l⟩

end Rule30.PortWrite.Gate
