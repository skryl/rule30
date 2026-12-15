import Rule30.CompassBellApertureSevenHarborTail
import Rule30.CompassBellApertureSevenHarborDelay
import Rule30.CompassBellApertureSevenHarborEffect

namespace Rule30.Watched.Control.Seven.Edge.Harbor

def west : Period :=
  ⟨(List.range 2145).map (fun j => rail 0 (5+j)),by simp⟩

theorem western (j : Nat) : west.read j=rail 0 (5+j) := by
  have a (k l : Nat) : rail 0 (5+k+2145*l)=rail 0 (5+k) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic _ _ (by omega),ih]
  have h := a (j%2145) (j/2145)
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  rw [h,Period.read,List.get_eq_getElem]
  simp [west]

def extent (n : Nat) := 286*(n+9)+4

def code : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := -↑(extent w.length)
  data w := (List.range (extent w.length+1+(21+w.length))).map
    (fun j => delay (w.head?.getD false) w.length (↑j-↑(extent w.length)))

theorem encoded (w : List Bool) :
    code.row w=delay (w.head?.getD false) w.length := by
  let n := w.length
  let b := w.head?.getD false
  let d := extent n
  funext i
  rw [Encoding.row]
  by_cases l : i< -↑d
  · rw [if_pos (show i<code.start w from l)]
    change west.read (-↑d-i-1).toNat=delay b n i
    rw [western,delay,build,if_pos (by omega)]
    rw [show (-i).toNat=286*(n+9)+(5+(-↑d-i-1).toNat) by unfold d extent at *;omega]
    exact (follows b n _ (by omega)).symm
  rw [if_neg (show ¬i<code.start w from l)]
  have m : (code.data w).length=d+1+(21+n) := by simp [code,d,n]
  by_cases r : i≤21+↑n
  · have e : (i-code.start w).toNat<(code.data w).length := by
      rw [m];change (i- -↑d).toNat<_ ;omega
    rw [dif_pos e,List.get_eq_getElem]
    simp only [code,List.getElem_map,List.getElem_range]
    rw [show (↑((i- -↑(extent w.length)).toNat):Int)-↑(extent w.length)=i by
      change (↑((i- -↑d).toNat):Int)-↑d=i;omega]
  rw [dif_neg (by rw [m];change ¬(i- -↑d).toNat<_ ;omega)]
  change _=delay b n i
  rw [delay,build,if_neg (by omega),stripe,pack_bit,List.getElem?_eq_none
    (by simp only [data,List.length_map,List.length_range];omega)]
  simp [Period.read,code]

end Rule30.Watched.Control.Seven.Edge.Harbor
