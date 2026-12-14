import Rule30.CompassFourSigned

/-!
Every pair of registers has an effective finite patch between one
period-155 word and the blank right exterior. The input word for
the signed register has a sign bit followed by binary magnitude
bits in increasing significance order.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed

def digits (n : Nat) := List.ofFn fun i : Fin (n.log2+1) => n.testBit i.val
def bits (y : Int) := decide (y<0) :: digits y.natAbs
def value : List Bool → Int
  | [] => 0
  | b::w => if b then -↑(Watched.pack w) else ↑(Watched.pack w)

theorem value.bits (y : Int) : value (Signed.bits y)=y := by
  have d (n : Nat) : Watched.pack (digits n)=n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Watched.pack_bit]
    by_cases h : i<n.log2+1
    · rw [List.getElem?_eq_getElem (by simpa only [digits,List.length_ofFn] using h)]
      simp only [Option.getD_some,digits,List.getElem_ofFn]
    rw [List.getElem?_eq_none (by simp only [digits,List.length_ofFn];omega),Watched.short _ _ (by omega)]
    rfl
  rw [Signed.bits,value,d]
  split <;> simp_all <;> omega

def tape : Period :=
  ⟨List.ofFn fun i : Fin 155 => Quick.Decade.ground 0 i.val,by rw [List.length_ofFn];decide⟩

theorem tape.bit (n : Nat) : Signed.tape.read n=Quick.Decade.ground 0 n := by
  have e (i : Nat) : Quick.Decade.column (i%155)=Quick.Decade.column i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<155
      · rw [Nat.mod_eq_of_lt h]
      obtain ⟨m,rfl⟩ : ∃ m, i=m+155 := ⟨i-155,by omega⟩
      rw [Quick.Decade.periodic,show (m+155)%155=m%155 by omega,ih m (by omega)]
  simp only [Signed.tape,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,
    Quick.Decade.ground,Quick.Decade.field,e]

def anchor (z : Int) : Int := cut z+512*z+1
def size (z : Int) := (53-cut z).toNat
def patch (z : Int) := List.ofFn fun i : Fin (size z) => world z (anchor z+i.val)

def code (x : Fin 4) : Encoding where
  left := tape
  right := Watched.code.right
  start w := anchor (rank (input x (value w)))
  data w := patch (rank (input x (value w)))

theorem encoded (x : Fin 4) (w : List Bool) :
    (code x).row w=install (input x (value w)) := by
  let z := rank (input x (value w))
  funext j
  rw [Encoding.row]
  change (if j<anchor z then tape.read (anchor z-j-1).toNat else
    let k := (j-anchor z).toNat
    if h : k<(patch z).length then (patch z).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch z).length))=world z j
  split
  · rw [tape.bit,← world.west z (anchor z-j-1).toNat]
    unfold anchor at *
    rw [show cut z+512*z-↑(cut z+512*z+1-j-1).toNat=j by omega]
  · dsimp only
    split
    · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
      rw [show anchor z+↑(j-anchor z).toNat=j by omega]
    · rename_i h
      simp only [patch,List.length_ofFn,size,anchor] at h
      have low : cut z≤ -1 := by cases z <;> rw [cut] <;> omega
      rw [world.east z j (by omega)]
      simp [Watched.code,Period.read]

theorem prepare (x : Fin 4) (y : Int) :
    (code x).row (bits y)=install (input x y) := by
  rw [encoded,value.bits]

theorem simulates (x : Fin 4) (y : Int) (n : Nat) :
    run ((code x).row (bits y)) (512*n)=install (iterateSource next (input x y) n) := by
  rw [prepare,forever]

theorem halts (x : Fin 4) (y : Int) :
    Halts next stop (input x y) ↔ alarm.eventually ((code x).row (bits y)) := by
  rw [prepare,exact_halt]

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
