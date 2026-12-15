import Rule30.TwoSixValveRelay

/-!
After a first digit write keep its two upper samples. The ordinary
continuation has nothing to do. After a low-site edit the same
continuation can recover these upper bits and the following 7
without touching the new low bit or any earlier address.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray.Field (Board Calibrated)
open Log (Holds address cell)

def target (u v : Bool) (j : Nat) : Bool := if j=0 then u else if j=1 then v else true

def duration (s : Board) (i : Nat) (u v : Bool) :=
  2^(i+1)*rounds s (i+1) (target u v) 5

def closeAt (s : Board) (i : Nat) (u v : Bool) := s.after (duration s i u v)

def change (d : Nat) := d ^^^ 1

variable {s : Board} {o i j d : Nat} {w : List Nat} {u v : Bool}

theorem fixed (h : Holds s o (w++[d])) :
    let a := address o w.length
    s.read a=d.testBit 0 ∧ s.read (a+1)=d.testBit 1 ∧ s.read (a+2)=d.testBit 2 ∧
      s.read (a+3)=true ∧ s.read (a+4)=true ∧ s.read (a+5)=true := by
  have p := h.word w.length (by simp)
  rw [List.getElem_append_right (Nat.le_refl _)] at p
  simp only [Nat.sub_self,List.getElem_cons_zero] at p
  have t := h.endAt
  rw [cell,show address o (w++[d]).length=address o w.length+3 by
    simp only [address,List.length_append,List.length_singleton];omega] at t
  have a : ∀ b c e : Bool, ∀ n : Nat, Log.triple b c e=n →
      b=n.testBit 0 ∧ c=n.testBit 1 ∧ e=n.testBit 2 := by
    rintro b c e _ rfl
    cases b <;> cases c <;> cases e <;> decide
  obtain ⟨x,y,z⟩ := a _ _ _ _ p
  exact ⟨x,y,z,a _ _ _ _ t⟩

theorem idle (h : Holds s o (w++[d])) :
    closeAt s (address o w.length) (d.testBit 1) (d.testBit 2)=s := by
  let a := address o w.length
  obtain ⟨_,m,k,z,f,r⟩ := fixed h
  have e : ∀ j<5, (s.after (2^(a+1)*0)).read (a+1+j)=
      target (d.testBit 1) (d.testBit 2) j := by
    intro j l
    rw [Nat.mul_zero,Log.after_zero]
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases this with h|h|h|h|h <;> subst j
    · exact m
    · exact k
    · exact z
    · exact f
    · exact r
  have g := Nat.eq_zero_of_le_zero (first h.good e)
  rw [closeAt,duration,g,Nat.mul_zero,Log.after_zero]

theorem kept (h : Calibrated s) (e : j≤i) : (closeAt s i u v).read j=s.read j :=
  Log.keep h (Nat.lt_succ_of_le e) _

theorem written (h : Calibrated s) :
    (closeAt s i u v).read (i+1)=u ∧ (closeAt s i u v).read (i+2)=v ∧
    (closeAt s i u v).read (i+3)=true ∧ (closeAt s i u v).read (i+4)=true ∧
    (closeAt s i u v).read (i+5)=true := by
  have g := (matched h (i+1) (target u v) 5).2
  exact ⟨g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide)⟩

def altered (s : Board) (i : Nat) (d : Nat) :=
  closeAt (touch s i) i (d.testBit 1) (d.testBit 2)

structure Restored (s t : Board) (o : Nat) (w : List Nat) (d : Nat) : Prop where
  head : Head t
  keep : ∀ j<address o w.length, t.read j=s.read j
  word : Holds t o (w++[d])

theorem opposite (h : Holds s o (w++[d])) (r : Head s)
    (l : 8≤address o w.length) (g : d<6) :
    Restored s (altered s (address o w.length) d) o w (change d) := by
  let i := address o w.length
  let t := altered s i d
  have c := safe h r l
  have k (j : Nat) (b : j<i) : t.read j=s.read j :=
    (kept c (Nat.le_of_lt b)).trans (initial h.good c b)
  have q : change d<6 := (ALU.partner g).1
  have a : cell t o w.length=change d := by
    have e : t.read i= !d.testBit 0 := by
      rw [show t=closeAt (touch s i) i (d.testBit 1) (d.testBit 2) from rfl,
        kept c (Nat.le_refl _),toggled h.good c,(fixed h).1]
    obtain ⟨m,x,_⟩ := written (i:=i) (u:=d.testBit 1) (v:=d.testBit 2) c
    change Log.triple (t.read i) (t.read (i+1)) (t.read (i+2))=_
    rw [e,show t.read (i+1)=_ from m,show t.read (i+2)=_ from x]
    exact (show ∀ d : Fin 6,
      Log.triple (!d.val.testBit 0) (d.val.testBit 1) (d.val.testBit 2)=change d.val
      by decide) ⟨d,g⟩
  refine ⟨(preserved h.good c r l).after c _,k,c.after _,?_,?_,?_⟩
  · intro n e
    rcases List.mem_append.mp e with f|f
    · exact h.symbols n (List.mem_append_left _ f)
    rw [List.mem_singleton.mp f];omega
  · intro j e
    by_cases b : j<w.length
    · have f := h.word j (by simp;omega)
      rw [List.getElem_append_left b] at f
      change cell t o j = _
      rw [List.getElem_append_left b,←f,cell,cell]
      simp only [k _ (by unfold i address;omega : address o j<i),
        k _ (by unfold i address;omega : address o j+1<i),
        k _ (by unfold i address;omega : address o j+2<i)]
    have m : j=w.length := by simp only [List.length_append,List.length_singleton] at e;omega
    subst j
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa only [Nat.sub_self,List.getElem_cons_zero] using a
  obtain ⟨_,_,z,f,x⟩ := written (i:=i) (u:=d.testBit 1) (v:=d.testBit 2) c
  rw [cell,show address o (w++[change d]).length=i+3 by
    simp only [i,address,List.length_append,List.length_singleton];omega]
  change Log.triple (t.read (i+3)) (t.read (i+4)) (t.read (i+5))=7
  rw [show t.read (i+3)=_ from z,show t.read (i+4)=_ from f,show t.read (i+5)=_ from x]
  rfl

end Rule30.Two.Six.Valve.Relay
