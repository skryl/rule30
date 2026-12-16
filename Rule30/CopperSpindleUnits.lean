import Rule30.TrackSignalAnchor

/-! Track variable blocks emit 20 or 40 cells. All their odd offsets are zero. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
set_option Elab.async false

def P : Word := [false,false,true,false,false]
def sub (u : Word) := u.flatMap (Track.emit P)
def z (n : Nat) := List.replicate n false
def unit (b : Bool) : Word := [b,false,false,false]
def copies (n : Nat) (u : Word) := (List.replicate n u).flatten
def chunk (b : Bool) := copies 5 (unit b)
def panel (w : Word) := w.flatMap chunk
def mass (w : Word) := (w.filter id).length

theorem anchor : TrackSignal.Anchor P 0 := by unfold TrackSignal.Anchor;decide
theorem add (u v : Word) : sub (u++v)=sub u++sub v := List.flatMap_append
theorem empty (n : Nat) : sub (z n)=z n := Track.emit_zeros P n
theorem size (n : Nat) : (z n).length=n := List.length_replicate

theorem blocks (n : Nat) (u : Word) : sub (copies n u)=copies n (sub u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show copies (n+1) u=u++copies n u by simp [copies,List.replicate_succ],add,ih]
    simp [copies,List.replicate_succ]

theorem width (n : Nat) (u : Word) : (copies n u).length=n*u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [show copies (n+1) u=u++copies n u by simp [copies,List.replicate_succ],
      List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem ones (n : Nat) : sub (List.replicate n true)=copies n P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,show sub (true::List.replicate n true)=P++sub (List.replicate n true) by rfl,ih]
    simp [copies,List.replicate_succ]

theorem repeated (n : Nat) (w : Word) (i : Nat) (h : i<n*w.length) :
    (copies n w)[i]?=w[i%w.length]? := by
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    rw [show copies (n+1) w=w++copies n w by simp [copies,List.replicate_succ]]
    by_cases l : i<w.length
    · rw [List.getElem?_append_left l,Nat.mod_eq_of_lt l]
    rw [Nat.succ_mul] at h
    rw [List.getElem?_append_right (by omega),ih _ (by omega),Nat.mod_eq_sub_mod (show w.length≤i by omega)]

def Clear (w : Word) := ∀i,i<w.length → i%2=1 → w[i]?=some false

theorem Clear.plus {u v : Word} (l : Clear u) (k : Clear v) (e : u.length%2=0) :
    Clear (u++v) := by
  intro i h o
  rw [List.length_append] at h
  by_cases b : i<u.length
  · rw [List.getElem?_append_left b,l _ b o]
  rw [List.getElem?_append_right (by omega),k _ (by omega) (by omega)]

theorem shape (w : Word) :
    (sub (panel w)).length=20*w.length+20*mass w ∧ Clear (sub (panel w)) := by
  induction w with
  | nil => exact ⟨rfl,fun i h => by simp [sub,panel] at h⟩
  | cons b w ih =>
    have d : (sub (chunk b)).length=20+20*b.toNat := by cases b <;> decide
    have c : Clear (sub (chunk b)) := by
      unfold Clear
      rw [show (∀ i,i<(sub (chunk b)).length → i%2=1 → (sub (chunk b))[i]?=some false) ↔
        (∀ i : Fin (sub (chunk b)).length,i.val%2=1 → (sub (chunk b))[i.val]?=some false) from
        ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩]
      cases b <;> decide
    rw [show panel (b::w)=chunk b++panel w by simp [panel],add]
    refine ⟨?_,c.plus ih.2 (by rw [d];omega)⟩
    rw [List.length_append,ih.1,d,List.length_cons]
    cases b <;> simp [mass] <;> omega

theorem balance (w : Word) : mass w+mass (w.map (!·))=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold mass at ih
    cases b <;> simp [mass] <;> omega

end Rule30.Copper.Spindle
