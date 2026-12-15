import Rule30.HiddenTileRailWrite

/-! Two finite seeds differ literally at the displayed site. The
high variant is already readable at tick zero and enters the
regular family of prefixes at the next sample. -/
namespace Rule30.HiddenTile.Rail

def west : Period :=
  ⟨List.ofFn (fun i : Fin 26 => (tile false).testBit (25-i.val)), by simp⟩

def blank : Nat := 0xa0a9ca53f4

def code : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun i : Fin 40 =>
    if i.val=11 then (w.head?.getD false) else blank.testBit i.val

theorem western (i : Int) (l : i<0) : west.read (0-i-1).toNat=lane false 0 i := by
  simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  change (tile false).testBit _=(tile false).testBit _
  congr 1
  omega

theorem encoded (b : Bool) (i : Int) :
    (code.row [b]) i= if i<0 then lane false 0 i else
      if i=11 then b else blank.testBit i.toNat := by
  rw [Encoding.row]
  dsimp only [code,List.head?_cons,Option.getD_some]
  by_cases l : i<0
  · rw [if_pos l,if_pos l]; exact western _ l
  rw [if_neg l,if_neg l]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,Int.sub_zero]
    simp only [show i.toNat=11 ↔ i=11 by omega]
  rename_i q
  simp only [List.length_ofFn] at q
  have f : blank.testBit i.toNat=false :=
    Nat.testBit_lt_two_pow (by
      have z : 2^40≤2^i.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (by decide) z)
  rw [if_neg (by omega),f]
  simp [Period.read]

theorem input (i : Int) : code.row [false] i≠code.row [true] i ↔ i=11 := by
  by_cases e : i=11
  · simp [encoded,e]
  simp [encoded,e]

theorem cold : State (code.row [false]) 0 false := by
  constructor
  · intro i l
    rw [encoded,if_pos l,Int.sub_zero]
  refine ⟨3,by decide,?_⟩
  rw [show (label false).width 3=40 by decide +kernel,
    show (label false).value 3=blank by decide +kernel]
  intro i _
  rw [encoded,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  split
  · rename_i h
    rw [show i=11 by omega];decide
  rfl

theorem hot : code.row [true]=setHigh (code.row [false]) 0 := by
  funext i
  by_cases e : i=11
  · rw [e,setHigh,Register.set,if_pos (by decide),encoded];decide
  rw [setHigh,Register.set,if_neg (by omega)]
  exact (Classical.not_not.mp (mt (input i).mp e)).symm

def Live (x : Row) (j : Int) (b : Bool) :=
  State x j b ∨ (b=true ∧ ∃ y, State y j false ∧ x=setHigh y j)

variable {x : Row} {j : Int} {b : Bool}

theorem Live.bit (p : Live x j b) : x (j+11)=b := by
  rcases p with p | ⟨rfl,y,_,rfl⟩
  · exact p.bit
  simp [setHigh,Register.set]

theorem Live.next (p : Live x j b) : State (run x 68) (j-10) b := by
  rcases p with p | ⟨rfl,y,q,rfl⟩
  · exact p.next
  exact q.raise

theorem Live.repeat (p : Live x j b) (m : Nat) : Live (run x (68*m)) (j-10*↑m) b := by
  cases m with
  | zero => simpa [run]
  | succ m =>
    rw [show 68*(m+1)=68+68*m by omega,run_add,
      show j-10*↑(m+1)=j-10-10*↑m by omega]
    exact Or.inl (p.next.repeat m)

theorem Live.raise (p : Live x j b) : Live (setHigh x j) j true := by
  cases b
  · refine Or.inr ⟨rfl,x,?_,rfl⟩
    exact p.resolve_right (by simp)
  have e : setHigh x j=x := by
    funext i
    rw [setHigh,Register.set]
    split
    · rename_i l;rw [l,p.bit]
    rfl
  rwa [e]

theorem initial (b : Bool) : Live (code.row [b]) 0 b := by
  cases b
  · exact Or.inl cold
  exact Or.inr ⟨rfl,_,cold,hot⟩

theorem reads (b : Bool) (m : Nat) :
    run (code.row [b]) (68*m) (11-10*↑m)=b := by
  rw [show (11:Int)-10*↑m=0-10*↑m+11 by omega]
  exact ((initial b).repeat m).bit

def altered (n : Nat) := Register.set (run (code.row [false]) (68*n)) (11-10*↑n) true

theorem written (n m : Nat) : run (altered n) (68*m) (11-10*↑(n+m))=true := by
  rw [altered,show (11:Int)-10*↑n=0-10*↑n+11 by omega,
    show (11:Int)-10*↑(n+m)=0-10*↑n-10*↑m+11 by omega]
  exact ((((initial false).repeat n).raise).repeat m).bit

end Rule30.HiddenTile.Rail
