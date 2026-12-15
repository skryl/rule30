import Rule30.DoubleRelayAlternateRun

/-!
The raw digit, the fixed detectors and the station give the same
payload on every round of the orbit. The program never changes.
Both WV and V are returned infinitely often.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

def fresh (d : Data) (b : Bool) (k : Nat) := run (input d b) (date d k)

theorem selected (d : Data) (b : Bool) (k : Nat) :
    result d b (k*turns d)=pending (swap b k) ∧
      queue d b (k*turns d)=[swap b k,true] := by
  have h := segment d b k 0 (by unfold turns;omega)
  exact h

theorem generated (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Gate d (k*turns d) (fresh d b k) (pending (swap b k)) := by
  rw [←(selected _ _ _).1]
  exact written _ g _ _

theorem selector (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    let x := fresh d b k
    x (-301)=swap b k ∧ run x 5903 7=swap b k ∧
      Pent.read (run x 12469)=if swap b k then 2 else 3 := by
  have h := generated d g b k
  have u := h.arrival.2.now 9 (by cases swap b k <;> decide)
  have v := h.next.arrival.2.readout
  have z : atPhase d (k*turns d)=0 := Nat.mul_mod_left _ _
  rw [←run_add,step,z,command,if_pos rfl] at v
  exact ⟨h.raw.trans (by cases swap b k <;> decide),
    u.trans (by cases swap b k <;> decide),v.trans (by cases swap b k <;> decide)⟩

theorem payload (d : Data) (b : Bool) (k j : Nat) (u : j<(block d (swap b k)).length) :
    (queue d b (k*turns d+(j+2))).head?=some (block d (swap b k))[j] := by
  have v : j≤span d := by
    rw [size] at u
    split at u
    · omega
    unfold span;omega
  rw [(segment d b k (j+2) (by unfold turns;omega)).2,material _ _ _ v,
    digitAt _ _ _ u,List.getElem?_eq_getElem u]

theorem letters {d : Data} {b : Bool} {x : Row} {i : Nat} (h : Track d i x b)
    (k j : Nat) (u : j<(block d (swap b k)).length) :
    let n := k*turns d+(j+2)
    let c := (block d (swap b k))[j]
    run x (6566*n) (-301)=c ∧ reports c (run x (6566*n+455)) ∧
      head (run x (6566*n+5903))=c := by
  have v := payload d b k j u
  rw [(alive _ _ _).2] at v
  have e := Option.some.inj v
  exact ⟨(h _).raw.trans e,⟨_,(alive d b _).1,e,(h.events _ _).mpr ⟨_,rfl,rfl⟩⟩,
    by rw [run_add];exact (h _).station.trans e⟩

theorem readback {d : Data} {b : Bool} {x : Row} {i : Nat} (h : Track d i x b) (k : Nat) :
    List.ofFn (fun j : Fin (block d (swap b k)).length =>
      head (run x (6566*(k*turns d+(j.val+2))+5903)))=block d (swap b k) := by
  apply List.ext_getElem (by simp)
  intro j _ l
  rw [List.getElem_ofFn]
  exact (letters h k j l).2.2

theorem fifo (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    List.ofFn (fun j : Fin (block d (swap b k)).length =>
      head (run (input d b) (returnTime (k*turns d+(j.val+2)))))=block d (swap b k) := by
  have e (j : Nat) : returnTime j=663+(6566*j+5903) := by unfold returnTime;omega
  apply List.ext_getElem (by simp)
  intro j _ l
  rw [List.getElem_ofFn,e,run_add]
  exact (letters (track d g b) k j l).2.2

theorem alternate (d : Data) (k : Nat) :
    block d (swap true (2*k))=d.w++lastWord d ∧
    block d (swap true (2*k+1))=lastWord d := by
  simp [swap,block]

theorem delay (d : Data) (g : Good d) (b : Bool) (k j : Nat)
    (u : j<(lastWord d).length) :
    let shift := if swap b k then d.w.length else 0
    let n := k*turns d+(shift+j+2)
    reports (lastWord d)[j] (run (input d b) (seenTime n)) ∧
      head (run (input d b) (returnTime n))=(lastWord d)[j] := by
  let shift := if swap b k then d.w.length else 0
  have l : shift+j<(block d (swap b k)).length := by
    unfold shift block
    cases swap b k <;> simp [u]
  have e : (block d (swap b k))[shift+j]=(lastWord d)[j] := by
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem l,←List.getElem?_eq_getElem u]
    unfold shift block
    cases swap b k <;> simp [List.getElem?_append,if_neg (show ¬d.w.length+j<d.w.length by omega),
      show d.w.length+j-d.w.length=j by omega]
  rw [←e]
  exact ⟨(heads d g _ _ _).mpr ⟨_,rfl,payload _ _ _ _ l⟩,by
    rw [show returnTime (k*turns d+(shift+j+2))=663+(6566*(k*turns d+(shift+j+2))+5903)
      by unfold returnTime;omega,run_add]
    exact (letters (track d g b) k (shift+j) l).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
