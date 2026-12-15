import Rule30.CompassBellApertureSevenShoalLaunch

/-!
The same row layout for every control tape. The origin is just
before the last tagged digit. Reading the current two boundary
labels additionally recovers the phase for every later frame.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Tag (Bits)
open Well (Token Time cells)

def digits (v : Bits) := (Shore.parse table 0 v).filterMap Shore.unpack

def tagTime (v : Bits) := ((Shore.parse table 0 v).findSome? fun
  | Token.dc t _ _ => some t
  | _ => none).getD 0

def raw (t : Time) (s : Row) (d m k : Nat) : Bits :=
  table.encode (board k m (labels t) (line control s d))

private theorem lift (n : Nat) (f : Nat → Token) :
    cells n f=(List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Well.longer,ih,List.range_succ,List.map_append];rfl


theorem contents (t : Time) (s : Row) (d m k : Nat) :
    digits (raw t s d m k)=(List.range m).map (line control s d) := by
  rw [digits,raw,Shore.recover,board,first,lift,lift]
  simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    List.filterMap_map,Function.comp_def,Shore.unpack,List.nil_append,List.append_nil]
  simp

def offset (v : Bits) := ((digits v).filter Scan.tag).length-3

variable {s : Row} {d m k : Nat} {t : Time}

theorem Window.tagTime (h : Window control t s d m) (k : Nat) :
    Shoal.tagTime (raw t s d m k)=t := by
  have miss (l : List Nat) : l.findSome? (fun _ => (none : Option Time))=none := by
    induction l with
    | nil => rfl
    | cons a l ih => exact ih
  have := h.short
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Shoal.tagTime,raw,Shore.recover,board,first,lift,lift,List.range_succ_eq_map]
  simp only [List.findSome?_append,List.findSome?_map,Function.comp_def,miss]
  rfl

theorem Window.offset (h : Window control t s d m) (k : Nat) : Shoal.offset (raw t s d m k)=d := by
  rw [Shoal.offset,contents,List.filter_map,List.length_map]
  let p := Scan.tag ∘ line control s d
  have a : (List.range (d+3)).filter p=List.range (d+3) := by
    apply List.filter_eq_self.mpr
    intro i u
    rw [List.mem_range] at u
    simp only [p,Function.comp_apply,line,(read _ _ _).2,decide_eq_true_eq]
    omega
  have b : ((List.range (m-(d+3))).map (fun i => d+3+i)).filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i u
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    simp only [p,Function.comp_apply,line,(read _ _ _).2,decide_eq_true_eq]
    omega
  have := h.short
  change ((List.range m).filter p).length-3=d
  conv => lhs;rw [show m=d+3+(m-(d+3)) by omega,List.range_add,List.filter_append,a,b]
  simp


def rim (t : Time) : Period := ⟨List.ofFn (fun i : Fin 155 => west t (-↑i.val-1)),by rw [List.length_ofFn];omega⟩

def code (t : Time := 0) : Encoding where
  left := rim t
  right := ⟨[false],by decide⟩
  start v := -↑(offset v)
  data v := (digits v).map (load control)

theorem rim_read (t : Time) (i : Nat) : (rim t).read i=west t (-↑i-1) := by
  simp only [rim,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,west]
  congr 2
  omega

theorem Window.encoded (h : Window control t s d m) (k : Nat) :
    (code t).row (raw t s d m k)=s := by
  let v := raw t s d m k
  have z : (code t).start v= -↑d := congrArg (fun j : Nat => -(j:Int)) (h.offset k)
  have q : (code t).data v=(List.range m).map (fun i => s (↑i-↑d)) := by
    change (digits _).map (load control)=_
    rw [contents,List.map_map]
    simp only [Function.comp_def,line,(read _ _ _).1]
  funext i
  change (code t).row v i=_
  rw [Encoding.row,z]
  by_cases u : i< -↑d
  · rw [if_pos u]
    change (rim t).read _=_
    rw [rim_read,show -(↑(-↑d-i-1).toNat:Int)-1=i+↑d by omega]
    have e := h.west (i+↑d) (by omega)
    rw [Int.add_sub_cancel] at e
    exact e.symm
  rw [if_neg u]
  by_cases r : (i- -↑d).toNat<((code t).data v).length
  · rw [dif_pos r,List.get_eq_getElem]
    simp only [q,List.getElem_map,List.getElem_range]
    exact congrArg s (by omega)
  simp only [q,List.length_map,List.length_range] at r
  rw [q,dif_neg (by simp;omega),h.east i (by omega)]
  change (⟨[false],by decide⟩ : Period).read _=false
  simp [Period.read]

def snapshot (v : Bits) := (code (tagTime v)).row v

theorem Window.snapshot (h : Window control t s d m) (k : Nat) :
    Shoal.snapshot (raw t s d m k)=s := by
  rw [Shoal.snapshot,h.tagTime,h.encoded]

theorem encoded (k : Nat) (cs : List Nat) (x : Nat) (u : (plan cs).length%2=0) :
    (code 0).row (input k cs x)=installed cs x := (fit _ _ u).encoded k

end Rule30.Watched.Control.Seven.Edge.Shoal
