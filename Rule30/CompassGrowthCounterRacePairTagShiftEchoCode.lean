import Rule30.CompassGrowthCounterRacePairTagShiftEchoParse

/-!
A single finite-patch encoding from ordinary tapes, with the
same background phases for every input. The general construction
uses zero filler. The timing and board results also admit other
filler choices passing the finite sampled checks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Parse
open Queue.Flare (bit)
open Payload (port)

def low (n m c : Nat) := Payload.Parse.low n (m+c-1)

@[irreducible] def patch (n m c : Nat) (b : Bool) (v : Stream) :=
  List.ofFn fun i : Fin (port n m+1-low n m c).toNat =>
    board n m c b v (low n m c+↑i.val)

def install : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := low (size w) (Payload.Parse.index w) (pairs w)
  data w := patch (size w) (Payload.Parse.index w) (pairs w)
    (Payload.Parse.mark w) (Payload.Parse.data w)

variable {n m c j g t : Nat} {b : Bool} {v : Stream} {p : Int}

theorem outer (a : room n m c) (l : p<low n m c) (b : Bool) (v : Stream) :
    board n m c b v p=bit (12+39*↑(92+Payload.phaseIn (m+c-1):Nat)+p) := by
  have h : legal n (if b then some n else none) := by cases b <;> simp [legal]
  have r : 92+Payload.phaseIn m+steps c=92+Payload.phaseIn (m+c-1) := by
    unfold room at a;unfold steps Payload.phaseIn;omega
  have e : run (field n (if b then some n else none)) (92+Payload.phaseIn (m+c-1)) p=
      run ether (92+Payload.phaseIn (m+c-1)) p := by
    apply light_cone
    intro i _ u
    exact below h _ (by unfold low Payload.Parse.low Payload.phaseIn at l;unfold Payload.phaseIn at u;omega)
  rw [board,Payload.region _ _ _ _ _ (.inl (by
    unfold low Payload.Parse.low Race.start at l;unfold port;omega)),Payload.baseRow,
    Payload.core_field,←run_add,r,e,periodic]

theorem installed (a : room n m c) (b : Bool) (v : Stream) :
    let w := input c m b v
    install.row w=board n m c b (Payload.Parse.data w) := by
  dsimp only
  obtain ⟨h,k,q,d⟩ := coordinates a b v
  funext p
  rw [Encoding.row]
  dsimp only [install]
  rw [h,k,q,d]
  split
  · rename_i l
    rw [Stop.exterior_read,outer a l]
    apply Queue.Flare.same
    unfold low Payload.Parse.low Race.start Payload.phaseIn at l ⊢
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show low n m c+↑(p-low n m c).toNat=p by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l
  rw [blank a _ _ p (by omega)]
  simp [Watched.code,Period.read]

theorem same_shape (a : room n m c) (b d : Bool) (v u : Stream) :
    let z := input c m b v
    let w := input c m d u
    install.start z=install.start w ∧ (install.data z).length=(install.data w).length := by
  dsimp only [install]
  obtain ⟨h,k,e,_⟩ := coordinates a b v
  obtain ⟨p,q,f,_⟩ := coordinates a d u
  simp only [patch,List.length_ofFn,h,k,p,q,e,f]
  exact ⟨trivial,trivial⟩

theorem heads (a : sufficient n m c) (v : Stream) (l : openGroup c m b g) :
    let w := input c m b v
    let f := feed (run (install.row w)) n m c
    ∃u,report f (11*g)=some u ∧ u.length=6 ∧
      ∀i<6,(source w (6*g+i)).tape.head?=u[i]? := by
  dsimp only
  have h := commands (setup a b (Payload.Parse.data (input c m b v))) l
  dsimp only at h
  rw [roundtrip a.1] at h
  rw [installed a.1]
  exact h

theorem exact_alarm (a : room n m c) (b : Bool) (v : Stream) :
    let w := input c m b v
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ Column.sounds (Column.line (install.row w)) := by
  dsimp only
  rw [installed a]
  have h := verdict a b (Payload.Parse.data (input c m b v))
  rw [roundtrip a] at h
  exact h

theorem triple (a : sufficient n m c) (b : Bool) (v : Stream) (p : j≤m) :
    let w := input c m b v
    Cut.Reads (feed (run (install.row w)) n m c) c j b (v j) (v j) (v j) := by
  have h := Cut.ordinary_chain (setup a b (Payload.Parse.data (input c m b v))) p
  rw [bits a.1 b v p] at h
  dsimp only
  rw [installed a.1]
  exact h

theorem every_message (m : Nat) (b : Bool) (v : Stream) :
    let c := pairsFor m
    let n := scaleFor m
    let w := input c m b v
    let f := feed (run (install.row w)) n m c
    (∀g,openGroup c m b g → ∃u,report f (11*g)=some u ∧ u.length=6 ∧
      ∀i<6,(source w (6*g+i)).tape.head?=u[i]?) ∧
    (∀j≤m,Cut.Reads f c j b (v j) (v j) (v j)) ∧
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ Column.sounds (Column.line (install.row w))) :=
  ⟨fun _ h => heads (fits m) v h,fun _ p => triple (fits m) b v p,
    exact_alarm (fits m).1 b v⟩

end Parse

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
