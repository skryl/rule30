import Rule30.CyclicScanHornHead

/-! Ordinary Rule 30 sites on the checkpoint row display the entire current four-bit group. Only the fixed position in the initial program selects the sites. Empty uses four zero bits and has a separate occupancy flag. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open Symbol

def dWord (x : Row) := [x (-6),x (-5),x 7,x (-4)]
def hWord (x : Row) := [x 5,x (-6),x (-5),x (-4)]
def rawHead (x : Row) (p q j : Nat) :=
  if j=0 then [x (-6),x (-5),x 7,x 4]
  else if j=1 then [x (-6),x 3,x 5,x (-5)]
  else if j<2+p then [x (-6),x (-5),x (-3),x (-4)]
  else if j<second p q then dWord x
  else if j=second p q then hWord x
  else if j<early p q then [x (-7),x (-6),x (-5),x (-4)]
  else [x 0,x 3,x (-6),x (-5)]

variable {x : Row} {p q j : Nat} {a b : Bool}

theorem Ready.front (g : Ready x p q a b) (h : j<early p q) :
    rawHead (visit x j) p q j=bits (head (line p q a b j)) := by
  obtain ⟨m,n,k,u,v,_,t,e,f,w⟩ := g.slots j
  rw [upstream h,rawHead,lead]
  by_cases r : j=0
  · subst j
    rw [if_pos rfl,if_pos rfl,n,k,w,e]
    rw [show label p q a b 0=initial a b by rfl]
    cases a <;> cases b <;> rfl
  rw [if_neg r,if_neg r]
  by_cases s : j=1
  · subst j
    rw [if_pos rfl,if_pos rfl,n,t,f,k]
    rw [show label p q a b 1=middle a b by rfl]
    cases a <;> cases b <;> rfl
  rw [if_neg s,if_neg s]
  obtain ⟨c,d⟩ := g.retains (show 2≤j by omega) h
  simp only [dWord,hWord,m,n,k,u,v,c,d,if_pos h]
  split
  · rfl
  split
  · cases b <;> rfl
  split
  · cases a <;> rfl
  rfl

theorem Ready.back (g : Ready x p q a b) (h : early p q≤j) :
    rawHead (visit x j) p q j=bits (head (line p q a b j)) := by
  obtain ⟨_,n,k,_,_,d,e,_⟩ := g.slots j
  have h0 := dates p q
  have h1 : second p q<j := by unfold early at h;omega
  have h2 : 2+p≤j := by unfold second Horn.first at h1;omega
  simp only [rawHead,if_neg (by omega : ¬j=0),if_neg (by omega : ¬j=1),if_neg (Nat.not_lt.mpr h2),
    if_neg (Nat.not_lt.mpr (Nat.le_of_lt h1)),if_neg (Ne.symm (Nat.ne_of_lt h1)),
    if_neg (Nat.not_lt.mpr h),d,e,n,k,label,tail]
  by_cases t : j<boundary p q b
  · rw [if_pos t,zeroHead h1 t]
    cases a <;> rfl
  rw [if_neg t,downstream (Nat.le_of_not_lt t)]
  generalize odd _=v
  cases a <;> cases v <;> rfl

theorem Ready.word (g : Ready x p q a b) (j : Nat) :
    rawHead (visit x j) p q j=bits (head (line p q a b j)) :=
  if h : j<early p q then g.front h else g.back (Nat.le_of_not_lt h)

end Rule30.CyclicScan.Horn
