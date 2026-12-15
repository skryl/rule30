import Rule30.ForwardLoomToggleLine

/-! Finite patches. The left part is computed from length and
the western distance. The right part is the untouched Relay patch
with the original right exterior. No parity is supplied. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Memory (raw)
open Relay (depth tape)

def pad (t k : Nat) := 143*(due t k/4+1)
def origin (t k : Nat) : Int := 9-↑(pad t k)
def low (t j k : Nat) :=
  List.ofFn (fun i : Fin (pad t k+143*j) => west (due t k) (origin t k+↑i.val))

def code (j k : Nat) : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start w := origin (w.length-1) k
  data w := low (w.length-1) j k ++ Relay.code.data w

theorem width (w : List Bool) (j k : Nat) :
    ((code j k).data w).length=pad (w.length-1) k+143*j+Relay.size (w.length-1) := by
  simp only [code,low,Relay.code,List.length_append,List.length_ofFn]

private theorem plate (t k : Nat) (i : Int) (hi : i<origin t k) :
    Relay.code.left.read (origin t k-i-1).toNat=west (due t k) i := by
  rw [below _ _ (by dsimp [origin,pad,due] at hi ⊢;omega),plain]
  simp only [Relay.code,Rounds.left,Period.read,List.get_eq_getElem,
    List.length_ofFn,List.getElem_ofFn]
  apply same
  dsimp [origin,pad,due] at *
  omega

theorem western (w : List Bool) (j k : Nat) (i : Int) (hi : i<9+143*↑j) :
    (code j k).row w i=west (due (w.length-1) k) i := by
  rw [Encoding.row]
  by_cases l : i<origin (w.length-1) k
  · rw [if_pos (show i<(code j k).start w from l)]
    exact plate _ _ _ l
  rw [if_neg (show ¬i<(code j k).start w from l)]
  simp only [code,List.length_append,low,List.length_ofFn,List.get_eq_getElem]
  dsimp [origin] at *
  rw [dif_pos (by omega),List.getElem_append_left (by rw [List.length_ofFn];omega),
    List.getElem_ofFn]
  dsimp only
  congr 1
  omega

theorem eastern (w : List Bool) (j k : Nat) (i : Int) (hi : 9+143*↑j≤i) :
    (code j k).row w i=Relay.code.row w (i-143*↑j) := by
  rw [Encoding.row,Encoding.row]
  simp only [code,origin,Relay.code,site,List.length_append,low,List.length_ofFn,
    List.get_eq_getElem]
  rw [if_neg (by omega),if_neg (by omega)]
  split
  · rw [dif_pos (by omega),List.getElem_append_right (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,List.length_ofFn]
    exact congrArg (Relay.install (w.length-1) (Relay.wire w)) (by omega)
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem placed (m : Nat) (b : Bool) (j k : Nat) :
    (code j k).row (tape m b)=line m b j k := by
  funext i
  rw [line,join]
  by_cases hi : i<9+143*↑j
  · rw [western _ _ _ _ hi,Relay.length,Nat.add_sub_cancel]
    split
    · rfl
    rw [common _ _ (by omega),plain,east,(Memory.top m b).1 _ (by dsimp [site];omega)]
    apply same
    dsimp [site,due]
    omega
  rw [if_neg (by dsimp [ray];omega)]
  exact eastern _ _ _ _ (by omega)

def allows (j k : Nat) := j<k ∨ j=k ∧ j%2=0

theorem schedule (m : Nat) (b : Bool) (j k : Nat) :
    (b=true ∧ allows j k → first (line m b j k) (due (depth m) j+16)) ∧
    (¬(b=true ∧ allows j k) → ¬rings (line m b j k)) := by
  constructor
  · rintro ⟨rfl,e|⟨rfl,h⟩⟩
    · exact earlier m e
    exact (matched m j).1 h
  intro a
  cases b
  · exact live m j k
  have g : ¬allows j k := fun e => a ⟨rfl,e⟩
  dsimp [allows] at g
  by_cases h : j=k
  · subst k
    exact (matched m j).2 (by omega)
  exact later m (by omega)

theorem criterion (m : Nat) (b : Bool) (j k : Nat) :
    Prefix.alarm.eventually ((code j k).row (tape m b)) ↔ b=true ∧ allows j k := by
  rw [placed,Prefix.hears]
  have p := schedule m b j k
  exact ⟨fun f => Classical.byContradiction (fun a => p.2 a f),fun a => (p.1 a).rings⟩

theorem exact_halt (m : Nat) (b : Bool) (j k : Nat) :
    Prefix.alarm.eventually ((code j k).row (tape m b)) ↔
    Halts CTS.next Relay.target.marked (Relay.start (tape m b)) ∧ allows j k := by
  rw [criterion]
  cases b
  · exact ⟨fun ⟨a,_⟩ => by contradiction,
      fun ⟨⟨u,h⟩,_⟩ => False.elim ((Relay.endless m u).2 h)⟩
  exact ⟨fun ⟨_,a⟩ => ⟨⟨_,(Relay.generated m).2.1⟩,a⟩,fun ⟨_,a⟩ => ⟨rfl,a⟩⟩

end Rule30.ForwardLoom.Toggle
