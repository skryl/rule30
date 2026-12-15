import Rule30.WatchHeadFuseSignal

/-!
Any finite command list installs between two fixed periodic
backgrounds. Unused records are idle, including all records
to the right of the station.
-/
namespace Rule30.HeadFuse

def tape (w : List Pair) : Tape := fun n => (w[n]?).getD idle
def source (w : List Pair) := row (load (tape w))
def start (w : List Pair) : Int := 17-240*(w.length:Int)
def patch (w : List Pair) :=
  List.ofFn fun i : Fin (240*w.length) => source w (start w+↑i.val)

def left : Period :=
  ⟨List.ofFn fun i : Fin 240 => (tile idle).testBit (239-i.val),
    by rw [List.length_ofFn];decide⟩
def right : Period :=
  ⟨List.ofFn fun i : Fin 240 => (tile idle).testBit i.val,
    by rw [List.length_ofFn];decide⟩

def install (f : List Bool → List Pair) : Encoding where
  left := left
  right := right
  start := fun w => start (f w)
  data := fun w => patch (f w)

theorem leftBit (n : Nat) : left.read n=(tile idle).testBit (239-n%240) := by
  simp only [Period.read,left,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem rightBit (n : Nat) : right.read n=(tile idle).testBit (n%240) := by
  simp only [Period.read,right,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem last (w : List Pair) (n : Nat) (g : w.length≤n) : tape w n=idle := by
  rw [tape,List.getElem?_eq_none g];rfl

theorem under (w : List Pair) (j : Int) (l : j<start w) :
    source w j=left.read (start w-j-1).toNat := by
  unfold start at *
  rw [source,row,load,if_neg (by unfold slot;omega),
    last _ _ (by unfold slot;omega),leftBit]
  congr 1
  unfold index;omega

theorem over (w : List Pair) (j : Int) (l : 17≤j) :
    source w j=right.read (j-17).toNat := by
  rw [source,row,load,if_pos (by unfold slot;omega),rightBit]
  congr 1
  unfold index;omega

theorem installed (f : List Bool → List Pair) (u : List Bool) :
    (install f).row u=source (f u) := by
  funext j
  let w := f u
  change (if j<start w then left.read (start w-j-1).toNat else
    let k := (j-start w).toNat
    if h : k<(patch w).length then (patch w).get ⟨k,h⟩
    else right.read (k-(patch w).length))=source w j
  split
  · exact (under _ _ (by assumption)).symm
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start w+↑(j-start w).toNat=j by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h ⊢
  rw [show (j-start w).toNat-240*w.length=(j-17).toNat by unfold start at *;omega]
  exact (over _ _ (by unfold start at *;omega)).symm

theorem witness (w : List Pair) :
    (∃ n,(tape w n).high=true) ↔ (⟨true,true⟩ : Pair)∈w := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n,a⟩
    by_cases l : n<w.length
    · rw [tape,List.getElem?_eq_getElem l] at a
      exact ⟨n,l,(show ∀ b : Pair,b.high=true → b=⟨true,true⟩ by
        intro b;cases b;decide +revert +kernel) _ a⟩
    rw [last _ _ (by omega)] at a
    contradiction
  rintro ⟨n,l,e⟩
  exact ⟨n,by rw [tape,List.getElem?_eq_getElem l,e];rfl⟩

theorem exact (f : List Bool → List Pair) (u : List Bool) :
    sensor.eventually ((install f).row u) ↔ (⟨true,true⟩ : Pair)∈f u := by
  rw [installed,source,found,witness]

theorem literal (f : List Bool → List Pair) (u : List Bool) :
    anywhere.eventually ((install f).row u) ↔ (⟨true,true⟩ : Pair)∈f u := by
  rw [installed,source,firing,←witness]
  constructor
  · rintro ⟨i,h⟩
    rw [load] at h
    split at h
    · contradiction
    exact ⟨_,h⟩
  rintro ⟨n,h⟩
  exact ⟨n,by rwa [positive]⟩

end Rule30.HeadFuse
