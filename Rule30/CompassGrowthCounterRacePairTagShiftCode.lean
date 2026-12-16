import Rule30.CompassGrowthCounterRacePairTagShiftSim

/-!
Count the original ones for the eastern field. On the west,
install the index of the first unexpected zero, if any. The
western installer stops at that zero and has no need for the
remaining length. Both installers use one common padded interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def mark : Tape → Option Nat
  | [] => none
  | true::false::w => (mark w).map (·+1)
  | _ => some 0

def scale (i : Nat) := (i/2+2)/13-1
def number (w : Tape) := scale (w.count true)
def cursor (w : Tape) := (mark w).map scale

def field (n : Nat) : Option Nat → Row
  | none => dry n
  | some k => wet n k

def stopAt (n : Nat) := head (amount n)+3

@[irreducible] def patch (n : Nat) (p : Option Nat) :=
  List.ofFn fun i : Fin (stopAt n-Race.start (n+1)).toNat =>
    field n p (Race.start (n+1)+↑i.val)

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := Race.start (number w+1)
  data w := patch (number w) (cursor w)

variable {n k : Nat} {p : Option Nat}

theorem count (a : Nat) (w : Tape) : (pairs a w).count true=a+w.count true := by
  induction a with
  | zero => simp [pairs]
  | succ a ih => simp [pairs,List.count_cons,ih];omega

theorem index (a : Nat) (w : Tape) : mark (pairs a (false::w))=some a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pairs,mark,ih];rfl

theorem absent_index (a : Nat) : mark (full a)=none := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (mark (full a)).map _=none
    rw [ih];rfl

theorem plain_code (n : Nat) :
    number (finite n)=n ∧ cursor (finite n)=none := by
  constructor
  · rw [number,finite,full,count]
    simp [scale,block]
    <;> omega
  rw [cursor,finite,absent_index];rfl

theorem marked_code (h : k≤n) :
    number (extra n k)=n ∧ cursor (extra n k)=some k := by
  constructor
  · rw [number,extra,turn,full,count]
    simp [List.count_cons,count,scale,block]
    <;> omega
  rw [cursor,extra,turn,index]
  change some (scale (2*block k))=some k
  congr 1
  unfold scale block;omega

def legal (n : Nat) (p : Option Nat) := ∀k,p=some k → k≤n

theorem below (h : legal n p) (j : Int) (l : j<Race.start (n+1)) :
    field n p j=ether j := by
  cases p with
  | none => rw [field,dry,upper,if_pos (by unfold head;unfold Race.start at l;omega)]
  | some k =>
    have e := h k rfl
    exact Race.outside (k+1) (amount n) j (by unfold Race.start at *;omega)

theorem beyond (n : Nat) (p : Option Nat) (j : Int) (l : stopAt n≤j) :
    field n p j=false := by
  cases p with
  | none => rw [field,dry,upper,if_neg (by unfold stopAt at l;omega),decide_eq_false (by unfold stopAt at l;omega)]
  | some k => exact Race.blank _ _ _ l

theorem encoded {w : Tape} (a : number w=n) (b : cursor w=p) (h : legal n p) :
    code.row w=field n p := by
  funext j
  rw [Encoding.row]
  dsimp only [code]
  rw [a,b]
  split
  · rename_i l
    rw [Stop.exterior_read,below h _ l,ether]
    apply Queue.Flare.same
    unfold Race.start at *
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show Race.start (n+1)+↑(j-Race.start (n+1)).toNat=j by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l
  rw [beyond n p j (by omega)]
  simp [Watched.code,Period.read]

theorem finite_row (n : Nat) : code.row (finite n)=dry n :=
  encoded (plain_code n).1 (plain_code n).2 (by simp [legal])

theorem extra_row (h : k≤n) : code.row (extra n k)=wet n k :=
  encoded (marked_code h).1 (marked_code h).2 (by simp [legal,h])

theorem split_input (n m : Nat) (p q : Option Nat) (j : Int) :
    (j<0 → field n p j=field m p j) ∧ (0≤j → field n p j=field n q j) := by
  constructor
  · intro l
    cases p <;> simp [field,dry,wet,Race.seed,l,upper,
      show j<head (amount n) by unfold head;omega,
      show j<head (amount m) by unfold head;omega]
  intro l
  cases p <;> cases q <;> simp [field,dry,wet,Race.seed,Int.not_lt.mpr l]

theorem uniform (h : k≤n) :
    code.start (extra n k)=code.start (finite n) ∧
    (code.data (extra n k)).length=(code.data (finite n)).length := by
  have f (a : Nat) (p : Option Nat) :
      (patch a p).length=(stopAt a-Race.start (a+1)).toNat := by
    simp only [patch,List.length_ofFn]
  dsimp only [code]
  rw [(marked_code h).1,(plain_code n).1,f,f]
  exact ⟨rfl,rfl⟩

theorem realizes (h : k≤n) :
    sim.Rel (CTS.initial program (finite n)) (code.row (finite n)) ∧
    sim.Rel (CTS.initial program (extra n k)) (code.row (extra n k)) ∧
    detector.eventually (code.row (finite n)) ∧ ¬detector.eventually (code.row (extra n k)) := by
  rw [finite_row,extra_row h]
  exact ⟨(finite_result n).1,(extra_result h).1,⟨_,(dry_first n).1⟩,fun ⟨t,p⟩ => wet_never h t p⟩

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
