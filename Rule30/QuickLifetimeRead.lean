import Rule30.QuickLifetimeCycle

/-!
Each ordinary epoch starts at 000 on sites 1 through 3. Its main
report is 0101011 on sites 1 through 7. The adjacent site 8 then
contains the complement of the value at the beginning of the epoch.
A second detector sees 0100 on sites 5 through 8.
-/
namespace Rule30.Quick.Lifetime
open Decade (packed)

def token (a n w : Nat) (hn : 0<n) : Detector :=
  ⟨1+↑a,List.ofFn fun i : Fin n => w.testBit i.val,by simp [Nat.ne_of_gt hn]⟩

theorem fires (a n w : Nat) (hn : 0<n) (hw : w<2^n) (r : Decade.Rail) (x : Nat) :
    (token a n w hn).fires (packed r x) ↔ x/2^a%2^n=w := by
  unfold Detector.fires token
  simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  have length : (List.ofFn (fun i : Fin n => w.testBit i.val)).length=n := List.length_ofFn
  rw [←Nat.shiftRight_eq_div_pow]
  have e (i : Nat) : packed r x (1+↑a+↑i)=(x >>> a).testBit i := by
    rw [Nat.testBit_shiftRight,show (1:Int)+↑a+↑i=1+↑(a+i) by omega,Decade.east]
  simp only [e]
  constructor
  · intro h
    exact (Twenty.equal_mod (n:=n) (x:=x >>> a) (y:=w)
      (fun j hj => h ⟨j,by omega⟩)).trans (Nat.mod_eq_of_lt hw)
  rintro h ⟨j,l⟩
  change (x >>> a).testBit j=w.testBit j
  rw [←h,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<n),Bool.true_and]

def writeMark := token 0 3 0 (by decide)
def lamp := token 0 7 106 (by decide)
def bell := token 4 4 2 (by decide)

theorem write_fires (r : Decade.Rail) (x : Nat) :
    writeMark.fires (packed r x) ↔ x%8=0 := by
  simpa using (fires 0 3 0 (by decide) (by decide) r x)

theorem lamp_fires (r : Decade.Rail) (x : Nat) :
    lamp.fires (packed r x) ↔ x%128=106 := by
  simpa using (fires 0 7 106 (by decide) (by decide) r x)

theorem bell_fires (r : Decade.Rail) (x : Nat) :
    bell.fires (packed r x) ↔ x/16%16=2 :=
  fires 4 4 2 (by decide) (by decide) r x

def row (x : Nat) := packed (ground 11) x
def schedule (d : Nat) := cmd (11+d)
def sweep (x d : Nat) := Decade.word x schedule d
def Stored (v : Bool) (u : Row) := ∃ x, Ready v x ∧ u=row x

variable {x : Nat} {v : Bool} {u : Row}

theorem tick (h : Ready v x) (d : Nat) (l : d≤15) :
    InBox (sweep x d) (states v d) ∧
    run (row x) d=packed (ground (11+d)) (sweep x d) := by
  induction d with
  | zero => exact ⟨h,rfl⟩
  | succ d ih =>
    obtain ⟨p,e⟩ := ih (by omega)
    have z := next p (by omega)
    refine ⟨z.2,?_⟩
    rw [run,e,step _ z.1]
    rfl

def Reading (v : Bool) (u : Row) (d : Nat) :=
  (writeMark.fires u ↔ d=0) ∧ (lamp.fires u ↔ d=slot v) ∧
  (bell.fires u ↔ d=pip v) ∧ (d=1 ∨ d=slot v → u 8=(!v))

theorem read (h : Stored v u) (d : Nat) (l : d<15) : Reading v (run u d) d := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨q,e⟩ := tick p d (by omega)
  have z := observation q (by omega)
  rw [e,Reading,write_fires,lamp_fires,bell_fires]
  exact ⟨z.1.trans (or_iff_left (by omega)),z.2.1,z.2.2.1,z.2.2.2.1⟩

theorem data (h : Stored v u) : u 7=v := by
  obtain ⟨x,p,rfl⟩ := h
  exact (observation p (by decide)).2.2.2.2.1 rfl

theorem reset (h : Stored v u) : Stored (!v) (run u 15) ∧ run u 15 9=(!v) := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨q,e⟩ := tick p 15 (by omega)
  rw [e,period]
  exact ⟨⟨_,again q,rfl⟩,((observation q (by decide)).2.2.2.2.2 rfl).2⟩

def change (u : Row) (w : Bool) : Row := fun i => if i=7 then w else u i

theorem changed (x : Nat) (w : Bool) : change (row x) w=row (storeBit x w) := by
  funext j
  by_cases neg : j≤0
  · rw [change,if_neg (by omega),row,row,packed,packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [change,row,row,Decade.east,Decade.east,stored_bit]
  split <;> split <;> first | rfl | omega

theorem update (h : Stored v u) (w : Bool) : Stored w (change u w) := by
  obtain ⟨x,p,rfl⟩ := h
  exact ⟨_,written p w,changed _ _⟩

end Rule30.Quick.Lifetime
