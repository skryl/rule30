import Rule30.TwoFiveTriple

/-! The literal and the three successive writes along one ray. -/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
open Tandem (take)
set_option Elab.async false

variable {p : Stage} {s : State} {d b c f : Bool} {x y : Row}

theorem ready {n a : Nat} (h : Has x 0 n a)
    {q : Nat} (ok : Dense.safe q=true) (g : LeftEq x ((Dense.cmd q).load y)) :
    Has x (-19) (19+n) (join 1 19 q a) ∧ LeftEq (frame x 1) y := by
  obtain ⟨v,l⟩ := readied (Dense.shielded ok) g
  have u : Has x (-19) 19 q := v
  refine ⟨u.append h,?_⟩
  intro j hi
  have z := l j hi
  change run x 13 (j+13-19)=_ at z
  rwa [show j+13-19=j-6 by omega] at z

theorem prefix_safe (p : Stage) : Dense.safe (prefixCode p)=true := by
  have h := safe p true
  rw [codes,List.all_cons,Bool.and_eq_true] at h
  exact h.1

theorem literal_safe (p : Stage) (d : Bool) : Dense.safe (literal p d)=true := by
  have h := safe p d
  rw [codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at h
  exact h.2.1

theorem clocks_safe (p : Stage) : (clocks p).all Dense.safe=true := by
  have h := safe p true
  rw [codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at h
  exact h.2.2

def tail (p : Stage) (y : Row) := Dense.load (clocks p) (Dense.load (finish p).tape y)

theorem entry (h : (gate p d).Live x y s) :
    Has x (-19) 27 (join 1 19 (prefixCode p) (packet s)) ∧
    LeftEq (frame x 1) ((Dense.cmd (literal p d)).load (tail p y)) :=
  ready h.data (prefix_safe _) (Device.Live.split (d:=raw p d) (e:=finish p) h).1.base

def word (p : Stage) (d : Bool) (s : State) :=
  join 1 19 (literal p d) (prepared p s)

theorem opened (a : Legal p b c f=true) (h : (gate p d).Live x y (label p b c f)) :
    Has (frame x 1) (-19) 27 (word p d (label p b c f)) ∧
    LeftEq (frame (frame x 1) 1) (tail p y) := by
  obtain ⟨l,g⟩ := entry h
  obtain ⟨e,k⟩ := prep p b c f a
  have z := Stride.sound l k
  rw [e] at z
  have l : Has (frame x 1) 0 8 (prepared p (label p b c f)) := by
    intro i hi
    rw [z _ hi,frame]
    congr 1
    omega
  exact ready l (literal_safe p d) g

private theorem raw_digit (p : Stage) (d b c f : Bool) (a : Legal p b c f=true) :
    let r := word p d (label p b c f)
    r.testBit 18=d ∧ (evolve r 2).testBit 18=(d ^^ b) ∧
    ((evolve r 2).testBit 19 || (evolve r 2).testBit 20)=c ∧
    ((evolve r 3).testBit 19 || (evolve r 3).testBit 20)=(!f) := by
  decide +revert +kernel

theorem digit (a : Legal p b c f=true) (h : (gate p d).Live x y (label p b c f)) :
    let z := frame x 1
    z (-1)=d ∧ run z 2 1=(d ^^ b) ∧
    (run z 2 2 || run z 2 3)=c ∧ run z 3 2=(run z 2 1 ^^ c) ∧
    (run z 3 3 || run z 3 4)=(!f) ∧ (!run z 4 3)=(run z 3 2 ^^ f) := by
  have w := (opened a h).1
  have r := w.after (m:=21) 2 (by decide)
  have t := w.after (m:=21) 3 (by decide)
  obtain ⟨j,k,m,n⟩ := raw_digit p d b c f a
  let z := frame x 1
  have g : (run z 2 2 || run z 2 3)=c := by
    rw [r 19 (by decide),r 20 (by decide)] at m
    exact m
  have e : (run z 3 3 || run z 3 4)=(!f) := by
    rw [t 19 (by decide),t 20 (by decide)] at n
    exact n
  refine ⟨(w 18 (by decide)).symm.trans j,(r 18 (by decide)).symm.trans k,g,?_,e,?_⟩
  · change (run z 2 1 ^^ (run z 2 2 || run z 2 3))=_
    rw [g]
  change (!(run z 3 2 ^^ (run z 3 3 || run z 3 4)))=_
  rw [e]
  cases f <;> simp [z]

end Rule30.Two.Feedback.Five.Triple
