import Rule30.CompassGrowthCounterRacePairTagShiftPayloadParse

/-!
One input encoder uses zero filler throughout. On all sufficiently
spaced payloads it needs only the initial ordinary source word.
The exterior is the same on every input. The two remote stations
depend only on the pair count and number of payload bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Parse
open Queue.Flare (bit)

def low (n m : Nat) := Race.start (n+1)-156-143*↑((phaseIn m+142)/143)

@[irreducible] def patch (n m : Nat) (b : Bool) (v : Stream) :=
  List.ofFn fun i : Fin (port n m+1-low n m).toNat =>
    boardFor n m b v (low n m+↑i.val)

def install : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := low (size w) (index w)
  data w := patch (size w) (index w) (mark w) (data w)

variable {n m j t : Nat} {b : Bool} {v : Stream} {p : Int}

theorem outer (l : p<low n m) (b : Bool) (v : Stream) :
    boardFor n m b v p=bit (12+39*↑(92+phaseIn m:Nat)+p) := by
  have h : legal n (if b then some n else none) := by cases b <;> simp [legal]
  have e : run (field n (if b then some n else none)) (92+phaseIn m) p=
      run ether (92+phaseIn m) p := by
    apply light_cone
    intro i _ u
    exact below h _ (by unfold low at l;omega)
  rw [in_strip _ _ _ _ _ (.inl (by unfold low Race.start at l;omega)),baseRow,core_field,e,periodic]

theorem installed (a : room n m) (b : Bool) (v : Stream) :
    let w := Tag.input n m b v
    install.row w=boardFor n m b (data w) := by
  dsimp only
  obtain ⟨h,k,d⟩ := coordinates a b v
  funext p
  rw [Encoding.row]
  dsimp only [install]
  rw [h,k,d]
  split
  · rename_i l
    rw [Stop.exterior_read,outer l]
    apply Queue.Flare.same
    unfold low Race.start phaseIn at l ⊢
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show low n m+↑(p-low n m).toNat=p by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l
  rw [isolated a _ _ p (by omega)]
  simp [Watched.code,Period.read]

theorem same_shape (a : room n m) (b d : Bool) (v u : Stream) :
    let z := Tag.input n m b v
    let w := Tag.input n m d u
    install.start z=install.start w ∧ (install.data z).length=(install.data w).length := by
  dsimp only [install]
  obtain ⟨h,k,_⟩ := coordinates a b v
  obtain ⟨p,q,_⟩ := coordinates a d u
  simp only [patch,List.length_ofFn,h,k,p,q]
  exact ⟨trivial,trivial⟩

theorem receive (a : sufficient n m) (v : Stream) (l : active n m b t) :
    let w := Tag.input n m b v
    read (install.row w) (port n m) (farPort n m) t=
      if t%11<6 then (Tag.source w (6*(t/11)+t%11)).tape.head? else none := by
  dsimp only
  rw [installed a.1,all_ticks (setup a b _) l,roundtrip a.1]

theorem exact_alarm (a : room n m) (b : Bool) (v : Stream) :
    let w := Tag.input n m b v
    Halts CTS.next CTS.halted (CTS.initial Tag.program w) ↔
      Column.sounds (Column.line (install.row w)) := by
  dsimp only
  rw [installed a,Tag.halts a]
  cases b with
  | false => exact iff_of_true rfl ⟨_,(alarm a _).2.1⟩
  | true =>
    refine iff_of_false (by decide) ?_
    rintro ⟨t,g⟩
    rw [(silent a _ t).2] at g
    contradiction

theorem every_message (m : Nat) (b : Bool) (v : Stream) :
    let n := scaleFor m
    let w := Tag.input n m b v
    let z := install.row w
    (∀t,active n m b t →
      read z (port n m) (farPort n m) t=
        if t%11<6 then (Tag.source w (6*(t/11)+t%11)).tape.head? else none) ∧
    (Halts CTS.next CTS.halted (CTS.initial Tag.program w) ↔ Column.sounds (Column.line z)) :=
  ⟨fun _ h => receive (fits m) v h,exact_alarm (fits m).1 b v⟩

theorem every_bit (a : sufficient n m) (v : Stream) (b : Bool) (l : j≤m)
    {d : Nat} (e : Cut.late n m d) :
    let w := Tag.input n m b v
    let z := install.row w
    let r := Cut.broken z (port n m) j d
    let T := 11*Cut.slot n m j
    read z (port n m) (farPort n m) (T+Cut.phase b)=some (v j) ∧
      Cut.delivered r (port n m) (farPort n m) (T+Cut.phase b)=some (!v j) ∧
      ∀t<T+6,t≠T+Cut.phase b →
        Cut.delivered r (port n m) (farPort n m) t=read z (port n m) (farPort n m) t := by
  dsimp only
  rw [installed a.1]
  have h := Cut.changed (setup a b (data (Tag.input n m b v))) l e
  dsimp only at h
  rw [bits a.1 b v l] at h
  exact ⟨h.2.1,h.2.2,h.1⟩

end Parse

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
