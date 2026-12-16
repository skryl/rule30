import Rule30.WatchHeadCanalPollLine

/-! A finite bit string between two fixed periods. Split it into
successive triples, padding only with zeros. The encoder neither
locates the first occupied address nor computes a vote. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
def groups (w : List Bool) (n : Nat) : Mask :=
  (w[3*n]?.getD false,w[3*n+1]?.getD false,w[3*n+2]?.getD false)
def size (w : List Bool) := 533*((w.length+2)/3)
def wire : Encoding where
  start _ := 1
  left := ⟨List.ofFn fun i : Fin 533 => ground 11 i.val,by rw [List.length_ofFn];omega⟩
  right := ⟨List.ofFn fun i : Fin 533 => ground 11 (532-i.val),by rw [List.length_ofFn];omega⟩
  data w := List.ofFn fun i : Fin (size w) => line (groups w) (1+↑i.val)

theorem outside (w : List Bool) (n : Nat) (e : w.length≤3*n) :
    groups w n=blank := by
  simp [groups,blank,List.getElem?_eq_none (show w.length≤3*n+1 by omega),
    List.getElem?_eq_none (show w.length≤3*n+2 by omega),List.getElem?_eq_none e]

theorem encoded (w : List Bool) : wire.row w=line (groups w) := by
  funext i
  rw [Encoding.row]
  simp only [wire,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i e
    have l : slot i=0 := by unfold slot;omega
    simp only [line,l,prior 0 _ _ _ i (by unfold post;omega),sea]
    rw [show (1-i-1).toNat%533=((0-i)%533).toNat by omega]
  rename_i e
  split
  · rw [show 1+↑(i-1).toNat=i by omega]
  rename_i k
  have h : w.length≤3*slot i := by unfold size at k;unfold slot;omega
  simp only [line,outside _ _ h,blank,untouched,align]
  rw [sea,show 532-((i-1).toNat-size w)%533=((0-i)%533).toNat by unfold size at k ⊢;omega]

theorem decoder (w : List Bool) :
    ((∃ t,Meter.alarm (run (wire.row w)) t) ↔ Answer (groups w)) ∧
    ((∃ t,Meter.Thirteen.alarm (run (wire.row w)) t) ↔ Answer (groups w)) ∧
    ((∃ j,Meter.Thirteen.empty (wire.row w) j) ↔ Answer (groups w)) := by
  rw [encoded]
  exact result _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
