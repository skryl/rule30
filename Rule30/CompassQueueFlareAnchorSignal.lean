import Rule30.CompassQueueFlareAnchor

/-! Two independent input bits. A zero in the second starts a faster response. A one in the first with a high second starts the slower response. The ordinary 01 keeps the exact site-2 rhythm forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

variable {x : Row} {q : Nat} {a b : Bool}

def beat (t : Nat) := clock (1+t)
def due (q : Nat) (b : Bool) := (if b then 16 else 5)+572*q
def shift (b : Bool) := if b then 1 else 12

def Hit (f : Nat → Bool) (d : Nat) :=
  (∀t<d,f t=beat t) ∧ f d=false ∧ beat d=true ∧ 1≤d ∧ beat (d-1)=false
def Silent (f : Nat → Bool) := ∀t,f t=beat t

theorem regular (t : Nat) (l : 1≤t) : beat (t-1)=true ∨ beat t=true := by
  rw [beat,beat,show 1+(t-1)=1+t-1 by omega]
  exact Mill.Socket.untouched (by omega)

theorem Hit.first {f : Nat → Bool} {d : Nat} (h : Hit f d) : First (double f) d := by
  have l := h.2.2.2.1
  refine ⟨⟨l,(h.1 _ (by omega)).trans h.2.2.2.2,h.2.1⟩,?_⟩
  rintro t p ⟨r,v,w⟩
  rw [h.1 _ (by omega)] at v w
  rcases regular t r with z|z <;> simp_all

theorem Silent.absent {f : Nat → Bool} (s : Silent f) (t : Nat) : ¬double f t := by
  rintro ⟨p,v,w⟩
  rw [s _] at v w
  rcases regular t p with z|z <;> simp_all

theorem Ready.silent (h : Ready x q) : Silent (trace x 2) := by
  intro t
  have v := (Cut.Locked.keep h (by decide) t).1 (2-286*↑q) (by omega)
  rw [field,slideRun,slide,Int.sub_add_cancel] at v
  rw [trace,v,beat,clock]
  exact same (by omega)

theorem zero (h : Ready x q) (a : Bool) :
    Wave (load x q a false) (site (22*q)) 12 := by
  rw [Wave,show center (site (22*q)) 12=atSite q 3 by unfold center site atSite;omega]
  constructor
  · intro i l
    rw [load,put,if_neg (by unfold atSite at *;omega),put,if_neg (by omega),
      h.west (by unfold atSite at *;omega)]
    exact same (by unfold phase atSite;omega)
  have v : word (load x q a false) (atSite q 3) 5=18 := by
    obtain ⟨_,_,p,r,s,u,_,_⟩ := h.bits
    rw [word,word,word,word,word,word,
      show atSite q 3+1=atSite q 4 by unfold atSite;omega,
      show atSite q 4+1=atSite q 5 by unfold atSite;omega,
      show atSite q 5+1=atSite q 6 by unfold atSite;omega,
      show atSite q 6+1=atSite q 7 by unfold atSite;omega]
    simp only [load,put,p,r,s,u,if_pos rfl,if_true,if_neg (show atSite q 3≠atSite q 8 by unfold atSite;omega),
      if_neg (show atSite q 4≠atSite q 8 by unfold atSite;omega),
      if_neg (show atSite q 5≠atSite q 8 by unfold atSite;omega),
      if_neg (show atSite q 6≠atSite q 8 by unfold atSite;omega),
      if_neg (show atSite q 7≠atSite q 8 by unfold atSite;omega),
      if_neg (show atSite q 4≠atSite q 3 by unfold atSite;omega),
      if_neg (show atSite q 5≠atSite q 3 by unfold atSite;omega),
      if_neg (show atSite q 6≠atSite q 3 by unfold atSite;omega),
      if_neg (show atSite q 7≠atSite q 3 by unfold atSite;omega)]
    rfl
  rw [v];decide

theorem one (h : Ready x q) : Wave (load x q true true) (site (22*q)) 1 := by
  obtain ⟨_,g,_,_,w,p,_,u⟩ := h.bits
  have e : put x (atSite q 3) true=x := by
    funext i
    rw [put];split
    · subst i;exact g.symm
    rfl
  rw [load,e,Wave,show center (site (22*q)) 1=atSite q 9 by unfold center site atSite;omega]
  constructor
  · intro i l
    by_cases a : i<atSite q 6
    · rw [put,if_neg (by unfold atSite at *;omega),h.west a]
      exact same (by unfold phase atSite;omega)
    rcases (show i=atSite q 6 ∨ i=atSite q 7 ∨ i=atSite q 8 by unfold atSite at *;omega)
      with rfl|rfl|rfl
    · rw [put,if_neg (by unfold atSite;omega),w,same (j:=83) (by unfold phase atSite;omega)]
      decide
    · rw [put,if_neg (by unfold atSite;omega),p,same (j:=84) (by unfold phase atSite;omega)]
      decide
    rw [put,if_pos rfl,same (j:=85) (by unfold phase atSite;omega)]
    decide
  have tab : ∀ i : Fin 32,i.val.testBit 0=true → (flight (1%26)).testBit i.val=true :=
    by decide +kernel
  apply tab ⟨_,short _ _ 5⟩
  rw [word_bit _ _ (show 0<5 by decide),Int.natCast_zero,Int.add_zero,put,
    if_neg (by unfold atSite;omega),u]

theorem signal (h : Ready x q) (l : a=true ∨ b=false) :
    Hit (trace (load x q a b) 2) (due q b) := by
  have w : Wave (load x q a b) (site (22*q)) (shift b) := by
    cases b
    · exact zero h a
    rw [show a=true from l.resolve_right (by decide)];exact one h
  have y : shift b+due q b+1=flightTime (22*q) ∧ shift b%11=1 := by
    constructor
    · cases b
      · change 12+(5+572*q)+1=18+26*(22*q);omega
      change 1+(16+572*q)+1=18+26*(22*q);omega
    cases b <;> decide
  have pos : 1≤due q b := by unfold due;split <;> omega
  have r : beat (due q b)=true := by
    rw [beat,clock,same (j:=40+39*6) (by unfold due;split <;> omega)];decide
  have e : beat (due q b-1)=false := by
    rw [beat,clock,same (j:=40+39*5) (by unfold due;split <;> omega)];decide
  refine ⟨?_,Column.contact (w.run _) (by omega),r,pos,e⟩
  intro t g
  by_cases c : t=due q b-1
  · rw [c,e];exact Column.contact (w.run _) (by omega)
  rw [trace,Column.incoming (w.run _) (by omega),Column.idle,beat,clock]
  exact same (by unfold Column.offset site;omega)

theorem intrinsic (h : Ready x q) (a b : Bool) :
    (∃ t,double (trace (load x q a b) 2) t) ↔ Halts CTS.next CTS.halted (Duet.start a b) := by
  rw [Duet.halts]
  constructor
  · rintro ⟨t,v⟩
    apply Classical.byContradiction
    intro l
    have c : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
    rw [c.1,c.2,identity h] at v
    exact h.silent.absent _ v
  exact fun f => ⟨_,(signal h f).first.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
