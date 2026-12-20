import Rule30.TrackSpoolLineMarker

/-! Both variants are constant-size patches between fixed period-five
tails. Width sets the translation. The first letter of the external
word is b and the length of its tail supplies d. -/
namespace Rule30.TrackSpool.Line
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def choose (tag : Bool) (d : Nat) (b : Bool) :=
  if tag then marked d b else seed d b
def start (tag : Bool) (d : Nat) := center d-(if tag then 12 else 2)
def coding (tag : Bool) : Encoding :=
  ⟨Lanes.left,Lanes.right,fun w => start tag w.tail.length,
    fun w => List.ofFn fun j : Fin 45 =>
      choose tag w.tail.length (w.headD false) (start tag w.tail.length+j.val)⟩

theorem guard (tag : Bool) (d : Nat) (b : Bool) (i : Int)
    (h : i<start tag d ∨ start tag d+45≤i) : choose tag d b i=Pulse.base 2 i := by
  cases tag
  · simp only [start,Bool.false_eq_true,↓reduceIte] at h
    rw [choose,if_neg Bool.false_ne_true,seed,Front.initial,Window.setAt,if_neg (by omega),
      Pulse.base,Pulse.base]
    apply decide_eq_decide.mpr
    unfold center;omega
  simp only [start,↓reduceIte] at h
  exact outside _ _ _ (by omega)

theorem install (tag b : Bool) (w : Word) :
    (coding tag).row (b::w)=choose tag w.length b := by
  have h : start tag w.length%5=0 := by unfold start center;split <;> omega
  funext i
  simp only [Encoding.row,coding,List.tail_cons,List.length_ofFn]
  split
  · rw [Lanes.leftBit,guard _ _ _ _ (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,List.headD_cons]
    congr 1
    omega
  rw [Lanes.rightBit,guard _ _ _ _ (by omega),Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem unmarked (b : Bool) (w : Word) :
    let x := (coding false).row (b::w)
    let d := w.length
    (∀ k y,read (run x (clock d k y)) (center d) d k y=
      iterateSource CTS.next (source d b) (Code.elapsed (source d b) (2*k+y.toNat))) ∧
    (Lanes.signal.eventually x ↔ Halts CTS.next CTS.halted (source d b)) ∧
    (b=false → Pulse.reports x (deadline d)) := by
  dsimp only
  rw [install,choose,if_neg Bool.false_ne_true]
  exact ⟨fun k y => orbit _ _ _ k y,signal _ _,fun h =>
    ⟨(scheduled _ _).2.mpr h,(scheduled _ _).1⟩⟩

theorem tagged (b : Bool) (w : Word) :
    let x := (coding true).row (b::w)
    let d := w.length
    (∀ t fuel,find (run x t) t fuel=if d<fuel then some d else none) ∧
    (∀ k y fuel,decode (run x (date d k y)) (date d k y) fuel k y=
      if d<fuel then some (iterateSource CTS.next (source d b)
        (Code.elapsed (source d b) (2*k+y.toNat))) else none) ∧
    ((∃ t≤horizon d,Lanes.signal.fires (run x t)) ↔ Halts CTS.next CTS.halted (source d b)) := by
  dsimp only
  rw [install,choose,if_pos rfl]
  exact ⟨fun _ _ => recover (support _ _ _) _,fun _ _ _ => observable _ _ _ _ _,bounded _ _⟩

end Rule30.TrackSpool.Line
