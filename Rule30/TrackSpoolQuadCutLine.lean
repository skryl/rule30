import Rule30.TrackSpoolQuadCutGate

/-! Transport a changed carry through the remaining active
and reserve lanes to the physical terminal word. -/
namespace Rule30.TrackSpool.Quad.Cut
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross Column)
set_option Elab.async false
set_option maxHeartbeats 1800000

def body (P : Word) (p : Bool) (r m : Nat) : Word → Word
  | [] => []
  | b::w => layer P p r m b ++ body P p r (m-1) w
def result (P : Word) (p : Bool) (m : Nat) (q : Q) (w : Word) :=
  sweep P p q (w.take m)
def point (v : Bool) (r j : Nat) := pitch r*j+localPos v
def target (v : Bool) := if v then 12 else 6
def Marked (v : Bool) (P : Word) (p : Bool) (q : Q) (w : Word) (j : Nat) :=
  v=true → (sweep P p q (w.take j)).lo=false ∧ w[j]?=some false

variable {v b p : Bool} {q a : Q} {w P : Word} {i j m r : Nat}

theorem spread (P : Word) (p : Bool) (r m : Nat) (w : Word) :
    (body P p r m w).length=pitch r*w.length := by
  induction w generalizing m with
  | nil => rw [List.length_nil,Nat.mul_zero];rfl
  | cons b w ih =>
    rw [body,List.length_append,layerWidth,ih,List.length_cons,Nat.mul_succ];omega

theorem closed (P : Word) (p : Bool) (r m : Nat) (w : Word) :
    ribbon P p r m w=body P p r m w ++ terminal := by
  induction w generalizing m with
  | nil => rfl
  | cons b w ih => rw [ribbon,body,ih,List.append_assoc]

theorem forward (P : Word) (p : Bool) (m : Nat) (q : Q) (b : Bool) (w : Word) :
    result P p m q (b::w)=result P p (m-1) (update P p m q b) w := by
  cases m <;> rfl

theorem signal (P : Word) (p : Bool) (r m : Nat) (q : Q) (w : Word) :
    (cross (code q) (body P p r m w)).1=code (result P p m q w) := by
  induction w generalizing m q with
  | nil => cases m <;> rfl
  | cons b w ih =>
    rw [forward]
    exact combine (process _ _ _ _ _ _) (ih _ _)

theorem convey (P : Word) (p : Bool) (m : Nat) (w : Word) (d : Opposite v q a) :
    Opposite v (result P p m q w) (result P p m a w) := by
  induction w generalizing m q a with
  | nil => cases m <;> exact d
  | cons b w ih =>
    rw [forward,forward]
    exact ih _ (sent _ _ _ d _)

theorem inside (u : panelNo v<r) : localPos v<pitch r := by
  have e : offset v<304 := by cases v <;> decide
  unfold localPos pitch;omega

theorem propagate (l : panelNo v<r) (f : j<m) (g : j<w.length)
    (k : Marked v P p q w j) :
    Changed v q (body P p r m w) (point v r j) (result P p m q w) := by
  induction w generalizing m j q with
  | nil => simp at g
  | cons b w ih =>
    rw [forward]
    cases j
    · rw [point,Nat.mul_zero,Nat.zero_add]
      have e : v=true → q.lo=false ∧ b=false := by
        intro t
        have u := k t
        simpa [sweep] using u
      apply extended (u:=body P p r (m-1) w) (fired P p m v q b e l)
        (by rw [layerWidth];exact inside l) (process _ _ _ _ _ _)
      exact fun a d => ⟨_,convey P p _ _ d,signal _ _ _ _ _ _⟩
    rename_i j
    have d : Marked v P p (update P p m q b) w j := by
      intro t
      have u := k t
      rw [update,if_neg (by omega)]
      exact u
    have h := prepended (process P p r m q b)
      (ih (m:=m-1) (by omega) (by simpa using g) d)
    rw [layerWidth] at h
    rw [show point v r (j+1)=pitch r+point v r j by unfold point;rw [Nat.mul_succ];omega]
    exact h

theorem bulb (v : Bool) (q : Q) :
    (cross (rows v (code q)) (before v (code q) terminal)).2[target v]?=
      some (cursor q v) := by
  cases v
  · rw [raw]
    change (cross ((code q).take 5) (token true ++ bits "111")).2[6]?=some q.lo
    rw [Cross.join]
    dsimp only
    rw [List.getElem?_append_left (by rw [Cross.width,tokenWidth];decide)]
    exact (History.pin _ _).1
  change (cross ((code q).drop 5) (cross ((code q).take 5) terminal).2).2[12]?=some q.hi
  rw [drop];exact (done q).2

theorem read (l : panelNo v<r) (f : j<m) (g : j<w.length)
    (k : Marked v P p (initial p) w j) :
    let u := lead p ++ ribbon P p r m w
    let y := hit (before v east u) (8+point v r j)
    (cross (rows v east) y).2[8+(pitch r*w.length+target v)]?=
      some (!cursor (result P p m (initial p) w) v) := by
  dsimp only
  have h := (start p).2
  have a := signal P p r m (initial p) w
  obtain ⟨t,d,e⟩ := propagate l f g k
  have t₁ : point v r j<(body P p r m w).length := by
    rw [spread,point]
    have r₁ := Nat.mul_le_mul_left (pitch r) (show j+1≤w.length from g)
    rw [Nat.mul_succ] at r₁
    have := inside l
    omega
  have l₀ : (before v east (lead p)).length=8 := (length _ _ _).trans (start p).1
  rw [closed,append v h,←l₀,right,Cross.join,projection v h]
  dsimp only
  rw [List.getElem?_append_right (by rw [Cross.width];omega),Cross.width,
    Nat.add_sub_cancel_left,append v a,left _ _ (by rwa [length]),Cross.join,e,projected d]
  dsimp only
  have c : (hit (before v (code (initial p)) (body P p r m w)) (point v r j)).length=
      pitch r*w.length := by rw [hit,List.length_modify,length,spread]
  rw [List.getElem?_append_right (by rw [Cross.width,c];omega),Cross.width,c,
    Nat.add_sub_cancel_left,bulb]
  cases v
  · exact congrArg some d
  exact congrArg some d.2

end Rule30.TrackSpool.Quad.Cut
