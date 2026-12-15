import Rule30.CompassBellApertureSevenShoreRead

/-!
One fixed input map from raw binary tape to physical row.
Count the tagged data tokens to locate site 2. Output the
data bits literally. A one-cell pad aligns the western phase.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner)
open Tag (Bits)

def offset (w : Bits) := ((read w).filter Scan.tag).length-3

variable {s : Row} {d m k : Nat}

theorem Window.offset (h : Window s d m) (k : Nat) : Shore.offset (tape s d m k)=d := by
  rw [Shore.offset,contents,List.filter_map,List.length_map]
  let p := Scan.tag ∘ line s d
  have a : (List.range (d+3)).filter p=List.range (d+3) := by
    apply List.filter_eq_self.mpr
    intro i u
    rw [List.mem_range] at u
    simp only [p,Function.comp_apply,line,(Scan.read _ _).2,decide_eq_true_eq]
    omega
  have b : ((List.range (m-(d+3))).map (fun i => d+3+i)).filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i u
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    simp only [p,Function.comp_apply,line,(Scan.read _ _).2,decide_eq_true_eq]
    omega
  have := h.short
  change ((List.range m).filter p).length-3=d
  conv => lhs;rw [show m=d+3+(m-(d+3)) by omega,List.range_add,List.filter_append,a,b]
  simp

def code : Encoding where
  left := ⟨[false,true],by decide⟩
  right := ⟨[false],by decide⟩
  start w := -↑(offset w+offset w%2)
  data w := List.replicate (offset w%2) true++(read w).map Scan.bit

theorem west (i : Nat) : code.left.read i=decide (i%2=1) := by
  change (⟨[false,true],by decide⟩ : Period).read i=_
  rw [Period.read,List.get_eq_getElem]
  simp only [List.length_cons,List.length_nil]
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> simp [e]

private theorem writeRow {w : Bits} (h : Window s d m)
    (z : code.start w= -↑(d+d%2))
    (q : code.data w=List.replicate (d%2) true++(List.range m).map (fun i => s (↑i-↑d))) :
    code.row w=s := by
  have l : (code.data w).length=d%2+m := by
    rw [q,List.length_append,List.length_replicate,List.length_map,List.length_range]
  funext i
  change code.row w i=_
  rw [Encoding.row]
  by_cases u : i<code.start w
  · rw [if_pos u,Shore.west,h.west i (by omega),stripe]
    rw [z] at u ⊢
    rw [decide_eq_decide]
    omega
  rw [if_neg u]
  by_cases r : (i-code.start w).toNat<(code.data w).length
  · rw [dif_pos r,List.get_eq_getElem]
    simp only [q] at r ⊢
    by_cases v : (i-code.start w).toNat<d%2
    · rw [List.getElem_append_left (by rw [List.length_replicate];exact v),
        List.getElem_replicate,h.west i (by omega),stripe,decide_eq_true (by omega : i%2=0)]
    rw [List.getElem_append_right (by rw [List.length_replicate];omega),List.getElem_map,
      List.getElem_range]
    apply congrArg s
    rw [List.length_replicate]
    omega
  rw [dif_neg r,h.east i (by omega)]
  change (⟨[false],by decide⟩ : Period).read _=false
  simp [Period.read]

theorem Window.encoded (h : Window s d m) (k : Nat) : code.row (tape s d m k)=s := by
  let w := tape s d m k
  have z : code.start w= -↑(d+d%2) := by
    change -(↑(Shore.offset w+Shore.offset w%2):Int)=_
    unfold w
    rw [h.offset]
  have q : code.data w=List.replicate (d%2) true++(List.range m).map (fun i => s (↑i-↑d)) := by
    change List.replicate (Shore.offset w%2) true++(read w).map Scan.bit=_
    unfold w
    rw [h.offset,contents,List.map_map]
    simp only [Function.comp_def,line,(Scan.read _ _).1]
  exact writeRow h z q

def start (w : Bits) := CTS.initial (scanner machine).program w
def reaches (w : Bits) := Halts CTS.next (scanner machine).Mark (start w)
def detects (w : Bits) := detector.eventually (code.row w)

theorem Window.correct (u : Window s d m) (p : m≤2^k) :
    reaches (tape s d m k) ↔ detects (tape s d m k) := by
  rw [reaches,start,initial,detects,u.encoded]
  exact u.correspondence p

end Rule30.Watched.Control.Seven.Edge.Shore
