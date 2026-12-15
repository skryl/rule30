import Rule30.CompassBellApertureSevenSparkFire

/-!
A fixed-length finite literal code. Exactly one input cell selects
between perpetual silence and perpetual recurrent reports.
-/
namespace Rule30.Watched.Control.Seven.Edge.Spark
open Harbor (detector)

theorem concrete : quietRow=wall 3 428 := by
  have h := Harbor.walk (n:=3) (x:=42) (t:=0) (by decide +kernel)
  rw [quietRow,Harbor.seed,if_pos rfl,h.1]
  rfl

def west : Period :=
  ⟨(List.range 2145).map (fun j => Harbor.rail 11 (5+j)),by simp⟩

theorem western (j : Nat) : west.read j=Harbor.rail 11 (5+j) := by
  have a (k l : Nat) : Harbor.rail 11 (5+k+2145*l)=Harbor.rail 11 (5+k) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,←Nat.add_assoc,Harbor.periodic _ _ (by omega),ih]
  have h := a (j%2145) (j/2145)
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  rw [h,Period.read,List.get_eq_getElem]
  simp [west]

def literal (b : Bool) := Spring.replace b quietRow 0

theorem site (b : Bool) : literal b 0=b := by
  cases b
  · change quietRow 0=false
    rw [concrete,whole,Control.center];decide +kernel
  change flip quietRow 0 0=true
  rw [concrete,edited,Control.center];rfl

theorem elsewhere (b : Bool) {i : Int} (h : i≠0) : literal b i=quietRow i := by
  cases b <;> simp [literal,Spring.replace,flip,h]

def code : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start _ := -4
  data w := (List.range 157).map (fun j => if j=4 then w.head?.getD false else quietRow (↑j-4))

theorem encoded (w : List Bool) : code.row w=literal (w.head?.getD false) := by
  funext i
  have l : (code.data w).length=157 := by simp [code]
  rw [Encoding.row]
  by_cases k : i< -4
  · rw [if_pos (show i<code.start w from k),elsewhere _ (by omega),concrete,whole,
      build,if_pos (by omega),diff _ (by omega)]
    change west.read (-4-i-1).toNat=_
    rw [western,show 5+(-4-i-1).toNat=(-i).toNat by omega]
  rw [if_neg (show ¬i<code.start w from k)]
  by_cases u : i≤152
  · have e : (i-code.start w).toNat<(code.data w).length := by rw [l];change (i- -4).toNat<157;omega
    rw [dif_pos e,List.get_eq_getElem]
    simp only [code,List.getElem_map,List.getElem_range]
    by_cases z : i=0
    · subst i
      rw [if_pos (by decide),site]
    rw [if_neg (by omega),show (↑((i- -4).toNat):Int)-4=i by omega,elsewhere _ z]
  rw [dif_neg (by rw [l];change ¬(i- -4).toNat<157;omega),elsewhere _ (by omega),concrete,
    whole,build,if_neg (by omega)]
  have e : (east 428).testBit (i-1).toNat=false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show east 428<2^152 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [e]
  have z (n : Nat) : code.right.read n=false := by
    change (⟨[false],by decide⟩ : Period).read n=false
    simp [Period.read]
  exact z _

theorem exactTimes (w : List Bool) (u : Nat) :
    detector.fires (run (code.row w) u) ↔
      w.head?.getD false=true ∧ ∃ k,u=17+30*k := by
  rw [encoded]
  exact switch 0 u _

theorem decision (w : List Bool) :
    detector.eventually (code.row w) ↔ w.head?.getD false=true := by
  constructor
  · rintro ⟨u,h⟩;exact ((exactTimes w u).mp h).1
  intro x
  exact ⟨17,(exactTimes w _).mpr ⟨x,0,rfl⟩⟩

end Rule30.Watched.Control.Seven.Edge.Spark
