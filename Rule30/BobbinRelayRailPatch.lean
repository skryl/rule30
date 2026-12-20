import Rule30.BobbinRelayRailContact

/-!
Substituting a generated OR result on its physical row. The 36-ray
description of its inverse image is exact everywhere, including both
boundaries and all the future instruction stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
open RingScan Shadow.Control
set_option Elab.async false

def Holds (x : Tape) (n : Nat) (a : State) (v : Bool) :=
  ∀ i<36,x (n+i)=signal a v i

def patch (x : Tape) (n : Nat) (a : State) (v : Bool) : Tape :=
  fun i => if n≤i ∧ i<n+36 then signal a v (i-n) else x i

variable {x : Tape} {n : Nat} {a : State} {v : Bool}

theorem Holds.carries (h : Holds x n a v) :
    inlet x (n+36)=key (target a v) := by
  rw [stream,agree (x:=drop x n) (y:=signal a v) (i:=36) h,emits]

theorem Holds.localPush (h : Holds x n a v) (i : Nat) (l : 2≤i) (r : i<36) :
    push x (n+i)=push (signal a v) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm 2 j,←Nat.add_assoc,push,push,Nat.add_assoc n j 2,Nat.add_assoc n j 1,
    h _ (by omega),h _ (by omega),h _ (by omega)]

theorem inside (x : Tape) (n : Nat) (a : State) (v : Bool) :
    Holds (patch x n a v) n a v := by
  intro i h
  rw [patch,if_pos (by omega),show n+i-n=i by omega]

theorem outside (h : Holds x n a (value a)) (v : Bool) (i : Nat)
    (e : i<n+2 ∨ n+34≤i) : patch x n a v i=x i := by
  rw [patch]
  split
  · have r := h (i-n) (by omega)
    rw [show n+(i-n)=i by omega] at r
    rw [r,border _ _ _ (by omega) (by omega)]
  rfl

theorem change (h : Holds x n a (value a)) (v : Bool) :
    push (patch x n a v)=replace (push x) (n+6) v := by
  funext i
  by_cases r : n+2≤i ∧ i<n+36
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n≤i by omega)
    rw [(inside x n a v).localPush _ (by omega) (by omega),gate _ _ _ (by omega),
      replace,replace,h.localPush _ (by omega) (by omega)]
    simp
  rw [replace,if_neg (by omega)]
  match i with
  | 0 => rw [push,push,outside h _ _ (by omega)]
  | 1 => rw [push,push,outside h _ _ (by omega),outside h _ _ (by omega)]
  | i+2 =>
    rw [push,push,outside h _ _ (by omega),outside h _ _ (by omega),
      outside h _ _ (by omega)]

theorem switched (h : Holds x n a (value a)) (v : Bool) :
    scan (replace (push x) (n+6) v)=patch x n a v := by
  rw [←change h,recover]

theorem sameTail (x : Tape) (n : Nat) (a : State) (v : Bool) :
    drop (patch x n a v) (n+36)=drop x (n+36) := by
  funext i
  exact if_neg (by omega : ¬(n≤n+36+i ∧ n+36+i<n+36))

def instruction (s : Tape) := Rec.concat plate 36 (load boundary s)

structure Ready (x : Tape) (n : Nat) (a : State) (s : Tape) : Prop where
  active : inlet x n=key a
  tail : drop x n=s

variable {s : Tape}

theorem produced (h : Ready x n a (instruction s)) :
    Holds (passes x 3) n a (value a) ∧ drop (passes x 3) (n+36)=s := by
  have eq (i : Nat) (l : i<36) : drop x n i=plate i :=
    (congrFun h.tail i).trans (if_pos l)
  constructor
  · intro i l
    have e := congrFun (read x n) i
    rw [h.active,compare eq _ l] at e
    exact e.trans ((table a).2 ⟨i,l⟩)
  · apply unload (q:=boundary)
    · rw [stream,agree eq,h.active,(table a).1]
    rw [Rec.split,h.tail,instruction,Rec.tail]

theorem next (h : Ready x n a (instruction s)) :
    Ready (passes x 3) (n+36) (target a (value a)) s :=
  ⟨(produced h).1.carries,(produced h).2⟩

theorem redirected (h : Ready x n a (instruction s)) (v : Bool) :
    Ready (scan (replace (passes x 2) (n+6) v)) (n+36) (target a v) s := by
  obtain ⟨w,t⟩ := produced h
  have e : push (passes x 3)=passes x 2 := invert _
  rw [←e,switched w]
  exact ⟨(inside _ _ _ _).carries,(sameTail _ _ _ _).trans t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
