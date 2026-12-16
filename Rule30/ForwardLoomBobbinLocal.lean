import Rule30.ForwardLoomBobbinNeutral

/-! A payload may now contain arbitrarily many phase shifts. Every
productive digit must still see the entry phase of the payload.
This permits repeated groups of five erasures between data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
set_option Elab.async false

def agree (p q : Digit) : Tape → Bool
  | [] => true
  | r::w => (r == 3 || q == p) && agree p (next q r) w

def Held : Tape → Tape → Prop
  | [],_ => True
  | p::s,w =>
    agree p p w=true ∧ (send p w).write=p ∧ Held s (send p w).ones

def flat (s : Tape) (w : Tape) : Tape :=
  s.foldl (fun u p => u.flatMap (put p)) w

def possible : Tape → Tape → Bool
  | [],_ => true
  | p::s,w =>
    ([0,1,2,3,4] : Tape).any (fun q=>agree p q w) && possible s (w.flatMap (put p))

def test (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    !possible (rep s 4) [r] || flat (rep s 4) [r] == flat (rep s 3) [r])

variable {s w x y : Tape} {p q : Digit}

theorem agree.append (p q : Digit) (u v : Tape) :
    agree p q (u++v)=(agree p q u && agree p (send q u).write v) := by
  induction u generalizing q with
  | nil => rfl
  | cons r u ih =>
    rw [List.cons_append,agree,ih,agree,send.cons,Bool.and_assoc]
    rfl

theorem agree.output (e : agree p q w=true) :
    (send q w).ones=w.flatMap (put p) := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    rw [agree,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at e
    have a : put q r=put p r := by
      rcases e.1 with rfl|rfl <;> rfl
    rw [send.cons,List.flatMap_cons,a]
    exact congrArg (List.append _) (ih e.2)

theorem digits (p : Digit) : p ∈ ([0,1,2,3,4] : Tape) := by decide +revert

theorem Held.results (h : Held s w) :
    possible s w=true ∧ below w s=flat s w ∧ act w s=s := by
  induction s generalizing w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨a,b,c⟩ := h
    rw [agree.output a] at c
    obtain ⟨x,y,z⟩ := ih c
    rw [possible,Bool.and_eq_true,List.any_eq_true,below,Action.act,b,agree.output a,y,z]
    exact ⟨⟨⟨p,digits p,a⟩,x⟩,rfl,rfl⟩

theorem Held.join (h : Held (x++y) w) :
    Held x w ∧ Held y (below w x) := by
  induction x generalizing w with
  | nil => exact ⟨trivial,h⟩
  | cons p x ih =>
    rw [List.cons_append,Held] at h
    obtain ⟨a,b⟩ := ih h.2.2
    exact ⟨⟨h.1,h.2.1,a⟩,b⟩

theorem possible.both (e : possible s (x++y)=true) :
    possible s x=true ∧ possible s y=true := by
  induction s generalizing x y with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    rw [possible,Bool.and_eq_true,List.any_eq_true,List.flatMap_append] at e
    obtain ⟨⟨q,_,h⟩,g⟩ := e
    rw [agree.append,Bool.and_eq_true] at h
    obtain ⟨u,v⟩ := ih g
    simp only [possible,Bool.and_eq_true,List.any_eq_true]
    exact ⟨⟨⟨q,digits _,h.1⟩,u⟩,⟨⟨_,digits _,h.2⟩,v⟩⟩

theorem flat.append (s x y : Tape) : flat s (x++y)=flat s x++flat s y := by
  induction s generalizing x y with
  | nil => rfl
  | cons p s ih =>
    change flat s ((x++y).flatMap (put p))=_
    rw [List.flatMap_append,ih]
    rfl

theorem flat.nil (s : Tape) : flat s []=[] := by
  induction s with
  | nil => rfl
  | cons p s ih => exact ih

theorem same (e : test s=true) (h : possible (rep s 4) w=true) :
    flat (rep s 4) w=flat (rep s 3) w := by
  induction w with
  | nil => rw [flat.nil,flat.nil]
  | cons r w ih =>
    obtain ⟨l,a⟩ := possible.both (x:=[r]) (y:=w) h
    have b := List.all_eq_true.mp e r (digits r)
    simp only [l,Bool.not_true,Bool.false_or,beq_iff_eq] at b
    rw [show r::w=[r]++w from rfl,flat.append,flat.append,b,ih a]

theorem repeats (e : test s=true) (h : Held (rep s 4) w) :
    below w (rep s 4)=below w (rep s 3) := by
  have g := h
  rw [rep.back] at g
  rw [h.results.2.1,(Held.join g).1.results.2.1]
  exact same e h.results.1

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
