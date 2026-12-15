import Rule30.DoubleRelaySkipLevel

/-!
The X strip toggles a mode once per positive decrement.
A zero branches to a preliminary Y shift or straight to the
ordinary loop. Empty Y always reaches the zero verdict.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Fixed (Bits)

def optional (b : Bool) (bs : Bits) (e : Bool) :=
  (bank .preDebit bs 1++[Task.bias b])++(bank .preCredit bs 1++[Task.exit e])

def prep : Bits → List Task
  | [] => optional false [] true
  | b::bs => optional b bs false

def introY (ys : Bits) := [Task.leave]++prep ys
def plan (ps : List Task) (ys : Bits) := ps++(introY ys++route ys)
def setup (xs ys : Bits) := plan (bank .turn xs 1) (Frame.trim ys)

def answer : Bits → Bool → Bool
  | [],_ => false
  | b::bs,q => outcome (b::bs) q

variable {ps : List Task} {n : Nat} {ys : Bits}

theorem half (b : Bool) (bs : Bits) (e : Bool) :
    Stage (charge true 0 (value (b::bs))) true (optional b bs e)
      (loop (value bs)) (!e) := by
  have d := (strip .preDebit bs).preCollect 0 b.toNat
  have c := (strip .preCredit bs).returnY 0
  rw [Nat.zero_add] at d c
  exact (d.join (single (bias _ _) (r:=true) rfl)).join
    (c.join (single (exit _ _) (by cases e <;> rfl)))

theorem hold (b : Bool) (bs : Bits) (e : Bool) (s : Config) :
    Stage s false (optional b bs e) s false := by
  have d := (strip .preDebit bs).silent (q:=false) rfl rfl s
  have c := (strip .preCredit bs).silent (q:=false) rfl rfl s
  exact (d.join (single (u:=.bias b) (.nil _) rfl)).join
    (c.join (single (u:=.exit e) (.nil _) (by cases e <;> rfl)))

theorem prepare (b : Bool) (bs : Bits) (q : Bool) :
    Stage (test q 0 (value (b::bs))) q (introY (b::bs)) (current (b::bs) q) q := by
  have e := single (leave (value (b::bs)) q) (r:=q) rfl
  cases q
  · exact e.join (hold _ _ _ _)
  exact e.join (half b bs false)

theorem empty (q : Bool) :
    Stage (test q 0 0) q (introY []++route []) (finish false) false := by
  have e := single (leave 0 q) (r:=q) rfl
  have g := single final (r:=false) rfl
  cases q
  · exact (e.join (hold false [] true _)).join g
  exact (e.join (half false [] true)).join g

theorem remaining (p : ys=[] ∨ Frame.Peak ys) (q : Bool) :
    Stage (test q 0 (value ys)) q (introY ys++route ys)
      (finish (answer ys q)) (answer ys q) := by
  rcases p with rfl|e
  · exact empty _
  cases ys with
  | nil => exact False.elim (e.nonempty rfl)
  | cons b bs => exact (prepare b bs q).join (follow e q)

theorem program (h : Many .turn n ps) (p : ys=[] ∨ Frame.Peak ys) (q : Bool) :
    let r := answer ys (Layout.flip q n)
    Stage (test q n (value ys)) q (plan ps ys) (finish r) r :=
  (h.turn q _).join (remaining p _)

def verdict (xs ys : Bits) := answer (Frame.trim ys) (Pair.low (value xs))

theorem complete (xs ys : Bits) :
    Stage (entry (value xs) (value ys)) false (setup xs ys)
      (finish (verdict xs ys)) (verdict xs ys) := by
  have a := program (strip .turn xs) (Frame.peak ys) false
  rw [Frame.trimValue] at a
  exact a

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
