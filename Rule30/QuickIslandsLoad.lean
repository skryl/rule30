import Rule30.QuickIslandsWritten
import Rule30.QuickIslandsRun

/-! A fixed routing of the raw input. Every bit appears in one
instruction. No prefix parity or source history is used by the
installer. Phase-three bits enter a silent final record. -/
namespace Rule30.Quick.Islands.Tag

def pass1 (w : Tape) (i : Nat) :=
  if i%4=2 then inspect (bit w i) else blank

def pass2 (w : Tape) (i : Nat) :=
  if i%4=0 then toggle (bit w i)
  else if i%4=1 then
    if w.length%2=0 then inspect (bit w i) else toggle (bit w i)
  else blank

def pass3 (w : Tape) (i : Nat) :=
  if i%4=3 then toggle (bit w i) else blank

def last (w : Tape) := 3*w.length+2

def load (w : Tape) : Plan := fun j =>
  if j=0 then toggle true
  else if j<w.length+1 then pass1 w (j-1)
  else if j=w.length+1 then toggle (decide (w.length%4≠2))
  else if j<2*w.length+2 then pass2 w (j-(w.length+2))
  else if j<3*w.length+2 then pass3 w (j-(2*w.length+2))
  else if j=3*w.length+2 then toggle true
  else blank

def firstSlot (i : Nat) := i+1
def secondSlot (w : Tape) (i : Nat) := w.length+2+i
def thirdSlot (w : Tape) (i : Nat) := 2*w.length+2+i

def location (w : Tape) (i : Nat) :=
  if i%4=2 then firstSlot i else if i%4=3 then thirdSlot w i else secondSlot w i

variable {w : Tape} {i j : Nat}

theorem shape (w : Tape) (j : Nat) :
    (load w j).first=false → load w j=blank := by
  have t (b : Bool) : (toggle b).first=false → toggle b=blank := by
    cases b <;> simp [toggle,blank]
  have q (b : Bool) : (inspect b).first=false → inspect b=blank := by
    cases b <;> simp [inspect,blank]
  unfold load pass1 pass2 pass3
  repeat' split
  all_goals first | apply t | apply q | exact fun _ => rfl

theorem front (w : Tape) : load w 0=toggle true := by simp [load]

theorem one (a : i<w.length) : load w (firstSlot i)=pass1 w i := by
  unfold load firstSlot
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]

theorem separate (w : Tape) :
    load w (w.length+1)=toggle (decide (w.length%4≠2)) := by
  unfold load
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem two (a : i<w.length) : load w (secondSlot w i)=pass2 w i := by
  unfold load secondSlot
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show w.length+2+i-(w.length+2)=i by omega]

theorem three (a : i<w.length) : load w (thirdSlot w i)=pass3 w i := by
  unfold load thirdSlot
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show 2*w.length+2+i-(2*w.length+2)=i by omega]

theorem finish (w : Tape) : load w (last w)=toggle true := by
  unfold load last
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_pos rfl]

theorem beyond (a : last w<j) : load w j=blank := by
  unfold last at a
  unfold load
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]

theorem data (a : i<w.length) : (load w (location w i)).first=bit w i := by
  unfold location
  split
  · rw [one a,pass1,if_pos (by assumption)];rfl
  split
  · rw [three a,pass3,if_pos (by assumption)];rfl
  rw [two a,pass2]
  split
  · rfl
  rw [if_pos (by omega)]
  split <;> rfl

theorem installed (a : i<w.length) :
    board (load w) (-↑(addr (location w i)))=bit w i ∧
    run (board (load w)) (addr (location w i)) 0=(!bit w i) := by
  rw [raw _ _ (shape _ _),reaches,data a]
  exact ⟨rfl,rfl⟩

theorem end_marker (w : Tape) : board (load w) (-↑(addr (last w)))=true := by
  rw [raw _ _ (shape _ _),finish];rfl

theorem unique {w v : Tape} (h : board (load w)=board (load v)) : w=v := by
  have e (a b : Tape) (hb : board (load a)=board (load b)) : last a≤last b := by
    by_cases l : last a≤last b
    · exact l
    have z := end_marker a
    rw [hb,raw _ _ (shape _ _),beyond (by omega : last b<last a)] at z
    contradiction
  have l := e w v h
  have r := e v w h.symm
  unfold last at l r
  have len : w.length=v.length := by omega
  apply List.ext_getElem len
  intro i a b
  have z := (installed a).1
  rw [h,show location w i=location v i by simp [location,secondSlot,thirdSlot,len],
      (installed b).1] at z
  simpa [bit,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] using z.symm

end Rule30.Quick.Islands.Tag
