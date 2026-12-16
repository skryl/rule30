import Rule30.TagRelaySixteenReturn

/-! A finite, effective patch suffices for a full sixteen-value
return. Neither exterior beyond the patch is used. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble Store shell span digits shiftBy carry)
open Rule30.Packet (Has)

def duration (k : Nat) := 7434+73*k
def distance (k : Nat) := 524+6*k
def control (k : Nat) := issue (distance k) (carry k (fun _ => false))
def output (k : Nat) (i : Nibble) := shiftBy (arrive i) k

def Patch (x : Row) (k : Nat) (i : Nibble) :=
  (∀j,-↑(duration k)≤j → j<0 → x j=control k j) ∧ Has x 0 817 (input i)

variable {x : Row} {i : Nibble} {k : Nat}

private def extend (x : Row) (k : Nat) : Row := fun j => if j<0 then control k j else x j

private theorem Patch.launch (h : Patch x k i) :
    Flight (extend x k) (distance k) i (carry k (fun _ => false)) := by
  refine ⟨by unfold distance;omega,fun j l => if_pos l,?_⟩
  intro j q
  rw [extend,if_neg (by omega)]
  exact h.2 _ q

theorem Patch.sites (h : Patch x k i) (j : Int) (l : 0≤j) :
    run x (duration k) j=run (extend x k) (duration k) j := by
  apply light_cone
  intro t b _
  rw [extend]
  split
  · exact h.1 _ (by omega) (by omega)
  rfl

theorem Patch.shell (h : Patch x k i) :
    Has (run x (duration k)) 0 (span (output k i)) (shell (output k i)) := by
  intro j l
  rw [h.sites _ (by omega)]
  exact (h.launch.rotate (k:=k) (y:=fun _ => false)).word j l

theorem Patch.visible (h : Patch x k i) :
    Pins x 1 (digits i) ∧ Pins x (duration k+1) (digits (output k i)) := by
  have a : Store x x i := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro j l
    have z := h.launch.entry.word j l
    rwa [extend,if_neg (by omega)] at z
  exact ⟨read (t:=0) a,read (t:=duration k) ⟨fun _ _ => rfl,h.shell⟩⟩

private def patchCode (d : Nat) (source : List Bool → Row) (left right : Period) : Encoding where
  left := left
  right := right
  start := fun _ => -↑d
  data := fun w => List.ofFn (fun a : Fin (d+817) => source w (-↑d+a.val))

set_option maxRecDepth 12000 in
private theorem patchAt (d : Nat) (source : List Bool → Row) (left right : Period) (w : List Bool)
    (j : Int) (p : -↑d≤j) (q : j<817) :
    (patchCode d source left right).row w j=source w j := by
  rw [Encoding.row]
  simp only [patchCode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega)]
  congr 1
  omega

def encoder (k : Nat) (label : List Bool → Nibble) (left right : Period) : Encoding :=
  patchCode (duration k) (fun w =>
    trip (distance k) (carry k (fun _ => false)) (label w)) left right

theorem footprint (k : Nat) (label : List Bool → Nibble) (left right : Period) (w : List Bool) :
    ((encoder k label left right).data w).length=8251+73*k := by
  rw [encoder,patchCode,List.length_ofFn,duration]
  omega

theorem physical_return (k : Nat) (label : List Bool → Nibble) (left right : Period) (w : List Bool) :
    Patch ((encoder k label left right).row w) k (label w) := by
  have a (j : Int) (p : -↑(duration k)≤j) (q : j<817) :
      (encoder k label left right).row w j=
      trip (distance k) (carry k (fun _ => false)) (label w) j := by
    rw [encoder,patchAt _ _ _ _ _ _ p q]
  constructor
  · intro j l u
    rw [a _ l (by omega),trip,if_pos u]
    rfl
  intro j q
  rw [a _ (by omega) (by omega),trip,if_neg (by omega)]
  exact (installed _).2 j q

theorem all_inputs (label : List Bool → Nibble) (left right : Period) (w : List Bool) :
    Pins ((encoder 0 label left right).row w) 1 (digits (label w)) ∧
    Pins ((encoder 0 label left right).row w) 7435 (digits (arrive (label w))) := by
  have e : output 0 (label w)=arrive (label w) := by
    apply Fin.ext
    simp [output,shiftBy,Nat.mod_eq_of_lt (arrive (label w)).isLt]
  have a := (physical_return 0 label left right w).visible
  rwa [e] at a

end Rule30.TagRelay.Sixteen
