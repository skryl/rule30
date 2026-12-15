import Rule30.TwoSixPilotInput

/-!
Recover the stored table and its complete initial record at
every tick. The observer uses one pilot response per input bit.
The support length supplies scan fuel, independent of the program.
-/
namespace Rule30.Two.Six.Pilot
open Ray (Table)
open Ray.Field (Board)
open Arithmetic (Tape Agree)
open Log (Entry table raw address)

def arity (s : Board) := Ray.Fast.scan (read s) 0 s.width

def cell (v : Tape) (o j : Nat) :=
  let i := address o j
  Log.triple (v i) (v (i+1)) (v (i+2))

def size (s : Board) (o : Nat) :=
  Ray.Fast.scan (fun j => decide (cell (read s) o j=7)) 0 s.width

def original (s : Board) (m : Nat) :=
  let o := Ray.ROM.length m
  Log.record m (List.ofFn (fun j : Fin (size s o) => cell (read s) o j.val))

variable {m : Nat} (p : Table m) (c : Ray.State m)

def board := install (Log.input p c)
def before := wait ((board p c).width/2) (Log.input p c).length
def boot := (board p c).after (before p c)

theorem span : (Log.input p c).length=Ray.ROM.length m+3*((raw (Finite.initial c)).length+1) := by
  rw [Log.input,Log.size,Log.header_length]

theorem long : 5<(Log.input p c).length := by
  rw [span];have := Log.nonempty (Finite.initial c);omega

theorem calibrated_board : Ray.Field.Calibrated (board p c) := calibrated (long _ _)

theorem full : Log.Holds (Log.install p c) (Ray.ROM.length m) (raw (Finite.initial c)) := by
  have a := Log.written (table p) (Log.nonempty _) (Log.valid.initial c).raw
  rw [Log.header_length] at a
  exact a

theorem room (t : Nat) : (Log.input p c).length≤((board p c).after t).width+1 := by
  have u := (full p c).fuel
  unfold address Log.install at u
  rw [span,board,Board.after]
  dsimp only
  rw [width];omega

variable {p c}
theorem aligned_read {v : Tape} (h : ∀ i (l : i<(Log.input p c).length), v i=(Log.input p c)[i]) :
    Agree (Ray.ROM.length m) v (Ray.ROM.bits p) ∧
      ∀ j≤(raw (Finite.initial c)).length,
        cell v (Ray.ROM.length m) j=Log.cell (Log.install p c) (Ray.ROM.length m) j := by
  have eq (i : Nat) (l : i<(Log.input p c).length) : v i=(Log.install p c).read i :=
    (h _ l).trans (Log.sample (Log.nonempty _) i l).symm
  constructor
  · intro i l
    rw [eq _ (by rw [span];omega),(Log.initial p c).rom _ l]
  intro j b
  rw [cell,Log.cell]
  rw [eq _ (by rw [span];unfold address;omega),eq _ (by rw [span];unfold address;omega),
      eq _ (by rw [span];unfold address;omega)]

variable (p c)

theorem header (t : Nat) :
    Agree (Ray.ROM.length m) (read ((board p c).after t)) (Ray.ROM.bits p) :=
  (aligned_read (p:=p) (c:=c) (preserved (long p c) t)).1

theorem number (t : Nat) : arity ((board p c).after t)=m := by
  rw [arity,Ray.Fast.scan_eq]
  apply Ray.ROM.header (header p c t)
  have h := room p c t
  rw [span] at h
  unfold Ray.ROM.length at h;omega

theorem program (t : Nat) : Ray.ROM.decode (read ((board p c).after t)) m=p :=
  Ray.ROM.recover (header p c t)

theorem data (t : Nat) (j : Nat) (l : j≤(raw (Finite.initial c)).length) :
    cell (read ((board p c).after t)) (Ray.ROM.length m) j=
      (raw (Finite.initial c))[j]?.getD 7 := by
  rw [board,(aligned_read (p:=p) (c:=c) (preserved (long p c) t)).2 _ l]
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [(full p c).endAt,List.getElem?_eq_none (by omega),Option.getD_none]
  rw [(full p c).word _ g,List.getElem?_eq_getElem g,Option.getD_some]

theorem count (t : Nat) :
    size ((board p c).after t) (Ray.ROM.length m)=(raw (Finite.initial c)).length := by
  let s := (board p c).after t
  let f (j : Nat) := decide (cell (read s) (Ray.ROM.length m) j=7)
  let n := Odometer.first f s.width
  let w := raw (Finite.initial c)
  obtain ⟨_,a,b⟩ := Odometer.first_spec f s.width
  rw [size,Ray.Fast.scan_eq]
  change n=w.length
  have e (i : Nat) (l : i≤w.length) : f i=decide (w[i]?.getD 7=7) := by
    unfold f s;rw [data _ _ _ _ l]
  by_cases g : w.length<n
  · have u := a w.length g
    rw [e _ (by omega),List.getElem?_eq_none (by omega),Option.getD_none] at u
    contradiction
  by_cases g' : n<w.length
  · have k : w[n]<7 := (full p c).symbols _ (List.getElem_mem g')
    have q : n=s.width := b (by
      change f n=false
      rw [e _ (by omega),List.getElem?_eq_getElem g',Option.getD_some,decide_eq_false (by omega)])
    have u := room p c t
    rw [span] at u
    unfold s w at *;omega
  omega

theorem source (t : Nat) : original ((board p c).after t) m=Finite.initial c := by
  rw [original,count]
  have h : (List.ofFn (fun j : Fin (raw (Finite.initial c)).length =>
      cell (read ((board p c).after t)) (Ray.ROM.length m) j.val))=raw (Finite.initial c) := by
    apply List.ext_getElem List.length_ofFn
    intro j _ l
    rw [List.getElem_ofFn,data _ _ _ _ (by omega),List.getElem?_eq_getElem l,Option.getD_some]
  rw [h]
  exact Log.recovered Log.closed.empty (Log.valid.initial c)

end Rule30.Two.Six.Pilot
