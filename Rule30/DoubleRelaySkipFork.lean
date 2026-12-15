import Rule30.DoubleRelaySkipSwitch

/-!
The two live continuations share every lower cell at every
later frame. Count successful DECY instructions to see the
current amount, or simply compare the emitted instructions
in one level. One side emits nothing for the entire level.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site)
open Fixed (Bits)

def address (m : Nat) (ys : Bits) := site m (tape (route ys)).length

def heard : Nat → Row → Int → List Item
  | 0,_,_ => []
  | n+1,x,s => say x s++heard n (run x 143) (s-99)

def duration (bs : Bits) := 143*(3*2^bs.length)

structure Fork (m : Nat) (ys : Bits) (x y : Row) (q : Bool) : Prop where
  ordinary : Track m x (route ys) q (current ys q) (outcome ys q)
  altered : Track m y (route ys) (!q) (current ys (!q)) (outcome ys (!q))
  peak : Frame.Peak ys

variable {m n i j : Nat} {x y : Row} {q r b c : Bool}
variable {ps : List Task} {ys bs : Bits} {ds : Tape} {rs vs : List Item}

theorem listen (h : At m x (tape ps++ds) q) :
    heard ps.length x (site m (tape ps++ds).length)=messages ps q := by
  induction ps generalizing x q with
  | nil => rfl
  | cons p ps ih =>
    rw [consTape,List.append_assoc] at h ⊢
    rw [List.length_cons,heard,(identify h).2,drift,ih (move h),messages]

theorem unfoldRoute (b c : Bool) (bs : Bits) :
    route (b::c::bs)=level b c bs++route (c::bs) := by
  rw [route,levels,List.append_assoc];rfl

theorem burst (h : At m x (tape (route (b::c::bs))) q) :
    heard (3*2^bs.length) x (address m (b::c::bs))=messages (level b c bs) q := by
  rw [address,unfoldRoute,←interval b c] at *
  simp only [tape,List.flatMap_append] at h ⊢
  exact listen h

theorem travel (e : Frame.Peak (c::bs)) (h : At m x (tape (route (b::c::bs))) q) :
    At m (run x (duration bs)) (tape (route (c::bs))) (flag b q) := by
  rw [unfoldRoute] at h
  have v := shift h (pass b q e)
  rw [interval] at v
  exact v

theorem fork (e : Frame.Peak ys) (a : At m x (tape (route ys)) q)
    (g : At m y (tape (route ys)) (!q)) : Fork m ys x y q :=
  ⟨levelTrack e a,levelTrack e g,e⟩

theorem Fork.preserved (h : Fork m ys x y q) (i : Nat) (l : i≤(route ys).length) :
    let s := address m ys-99*↑i
    let a := run x (143*i)
    let b := run y (143*i)
    (∀ j<s,a j=b j) ∧ read a s=read b s :=
  lowerAll _ h.ordinary.ready h.altered.ready i l

theorem Fork.amounts (h : Fork m ys x y q)
    (g : Observed x (address m ys) i rs) (e : Observed y (address m ys) j vs) :
    max (tally rs) (tally vs)=value ys ∧ min (tally rs) (tally vs)=value ys/2 := by
  rw [h.ordinary.readY g,h.altered.readY e]
  cases ys with
  | nil => cases q <;> exact ⟨rfl,rfl⟩
  | cons u ys =>
    cases q <;> cases u <;> simp only [amount,List.tail_cons,value,Bool.not_true,Bool.not_false,
      show false.toNat=0 by rfl,show true.toNat=1 by rfl,if_true,if_false,Bool.false_eq_true] <;> omega

theorem Fork.pulses (h : Fork m (b::c::bs) x y q) :
    let s := address m (b::c::bs)
    let a := heard (3*2^bs.length) x s
    let d := heard (3*2^bs.length) y s
    (if q then a else d)=[] ∧
    3*value (c::bs)≤(if q then d else a).length := by
  dsimp only
  rw [burst h.ordinary.ready,burst h.altered.ready]
  cases q <;> exact ⟨suppressed _ _ _,activated _ _ _⟩

theorem Fork.progress (h : Fork m (true::ys) x y q) (e : Frame.Peak ys) :
    Fork m ys (run x (duration ys.tail)) (run y (duration ys.tail)) (!q) := by
  cases ys with
  | nil => exact False.elim (e.nonempty rfl)
  | cons c bs =>
    exact fork e (travel e h.ordinary.ready) (travel e h.altered.ready)

theorem Fork.merge (h : Fork m (false::ys) x y q) (e : Frame.Peak ys) :
    let t := duration ys.tail
    Track m (run x t) (route ys) false (current ys false) (outcome ys false) ∧
      Track m (run y t) (route ys) false (current ys false) (outcome ys false) := by
  cases ys with
  | nil => exact False.elim (e.nonempty rfl)
  | cons c bs =>
    exact ⟨levelTrack e (travel e h.ordinary.ready),levelTrack e (travel e h.altered.ready)⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
