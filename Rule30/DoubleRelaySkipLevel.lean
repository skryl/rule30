import Rule30.DoubleRelaySkipBank

/-!
At a level b,c,... the active loop has Y = b+2c+4k.
A zero remainder returns 2k+c to Y. A one returns k and
sets the flag suppressing the entire next level. A suppressed
level keeps its own input unchanged and clears the flag.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Fixed (Bits)

def front (b c : Bool) (bs : Bits) := bank .debit (c::bs) 1++[Task.choose b]
def back (b c : Bool) (bs : Bits) := bank (.pair b) bs 1++[Task.close b c]
def level (b c : Bool) (bs : Bits) := front b c bs++back b c bs

def amount (ys : Bits) (q : Bool) := if q then value ys.tail else value ys
def current (ys : Bits) (q : Bool) := loop (amount ys q)
def flag (b q : Bool) := b && !q

variable {b c : Bool} {bs : Bits}

theorem select (b : Bool) (e : Frame.Peak (c::bs)) :
    Stage (current (b::c::bs) false) false (front b c bs)
      (pay b (value (c::bs)) 0) b := by
  have z := (strip .debit (c::bs)).collect 0 b.toNat
  rw [Nat.zero_add] at z
  have d : Run (charge false (value (c::bs)) b.toNat) ((Task.choose b).emit false)
      (pay b (value (c::bs)) 0) := by
    have a := e.pos
    rw [show value (c::bs)=value (c::bs)-1+1 by omega]
    exact header _ _
  exact z.join (single d (by cases b <;> rfl))

theorem returnY (b c : Bool) (bs : Bits) :
    Stage (pay b (value (c::bs)) 0) b (back b c bs)
      (current (c::bs) b) b := by
  have z := (strip (.pair b) bs).pairs c.toNat 0
  rw [Nat.zero_add] at z
  have a := z.join (single (close _ b c) (r:=b) (by cases b <;> rfl))
  rw [show rate b*value bs+extra b c=amount (c::bs) b by
    cases b <;> simp [rate,extra,amount,value,Nat.add_comm]] at a
  exact a

theorem active (b : Bool) (e : Frame.Peak (c::bs)) :
    Stage (current (b::c::bs) false) false (level b c bs)
      (current (c::bs) b) b := (select b e).join (returnY _ _ _)

theorem quiet (b c : Bool) (bs : Bits) :
    Stage (current (b::c::bs) true) true (level b c bs)
      (current (c::bs) false) false := by
  let s := current (c::bs) false
  have a := (strip .debit (c::bs)).silent (q:=true) rfl rfl s
  have h : Stage s true [Task.choose b] s (!b) := by
    apply single
    · exact .nil _
    cases b <;> rfl
  have g := (strip (.pair b) bs).silent (q:=!b) (by cases b <;> rfl) rfl s
  have p : Stage s (!b) [Task.close b c] s false := by
    apply single
    · cases b <;> exact .nil _
    cases b <;> rfl
  exact (a.join h).join (g.join p)

theorem pass (b q : Bool) (e : Frame.Peak (c::bs)) :
    Stage (current (b::c::bs) q) q (level b c bs)
      (current (c::bs) (flag b q)) (flag b q) := by
  cases q
  · rw [show flag b false=b by cases b <;> rfl];exact active b e
  rw [show flag b true=false by cases b <;> rfl];exact quiet _ _ _

def levels : Bits → List Task
  | [] => []
  | [_] => [.last]
  | b::c::bs => level b c bs++levels (c::bs)

def route (ys : Bits) := levels ys++[.finish]

def outcome : Bits → Bool → Bool
  | [],q => q
  | b::bs,q => outcome bs (flag b q)

theorem finale (q : Bool) :
    Stage (current [true] q) q (route [true]) (finish (!q)) (!q) := by
  cases q
  · exact (single last (r:=true) rfl).join
      (single (s:=finish true) (u:=.finish) (.nil _) rfl)
  exact (single (s:=loop 0) (q:=true) (u:=.last) (.nil _) (r:=false) rfl).join
    (single final rfl)

theorem follow (e : Frame.Peak bs) (q : Bool) :
    Stage (current bs q) q (route bs) (finish (outcome bs q)) (outcome bs q) := by
  induction e generalizing q with
  | one => exact finale _
  | @more bs b h ih =>
    cases bs with
    | nil => exact False.elim (h.nonempty rfl)
    | cons c bs =>
      rw [route,levels,List.append_assoc,outcome]
      exact (pass b q h).join (ih _)

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
