import Rule30.DoubleRelayBobbinTrackHeddleRippleTable

/-! Both inputs are physical sites on a single trajectory. An
intervention at either operand may also change everything to the east
of that operand. The seventeen lower sites still evolve autonomously. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

/-- The installed waiting window deliberately omits both operands. -/
def Guard (x : Row) := Ready x ∧ Ends x waiting

def Launch (x : Row) := Ready x ∧ Ends x sent

def Agree (x y : Row) := ∀i<17,y i=x i

/-- Leave every other cell unchanged. -/
def put (x : Row) (b : Bool) : Row := fun i => if i=17 then b else x i

theorem same (x : Row) : put x (x 17)=x := by
  funext i
  rw [put];split
  · next g => rw [g]
  rfl

theorem keep (x : Row) (b : Bool) : Agree x (put x b) := by
  intro i h
  rw [put,if_neg (by omega)]

variable {x y z : Row} {i : Nat} {u : Cell}

private theorem equal (a : Agree x y) (j : Int) (d : Nat) (l : j+d≤17) :
    word y j d=word x j d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [word,word.eq_2 x,a _ (by omega),ih _ (by omega)]

theorem Agree.on (a : Agree x y) (h : On x i) : On y i := by
  refine ⟨?_,?_,?_⟩
  · intro j l
    rw [a _ (by omega)]
    exact h.base j l
  · rw [equal a _ _ (by decide)]
    exact h.fixed
  rw [equal a _ _ (by decide)]
  exact h.tape

private theorem moreAux (y : Row) (j : Int) (n : Nat) :
    word y j (n+1)=word y j n+2^n*(y (j+n)).toNat := by
  induction n generalizing j with
  | zero => simp [word]
  | succ n ih =>
    rw [word,ih,word.eq_2 y j n,Nat.pow_succ,show j+1+↑n=j+↑(n+1) by omega]
    rw [Nat.mul_assoc, Nat.mul_left_comm _ 2]
    omega

private theorem more (y : Row) :
    word y 0 18=word y 0 17+2^17*(y 17).toNat :=
  moreAux y 0 17

private theorem lift (a : Agree x y) (h : Ends x u) (w : u.w=17) :
    Ends y (extend u (y 17)) := by
  rw [Ends,w] at h
  apply List.mem_map.mpr
  exact ⟨_,h,by change _=word y 0 18;rw [more,equal a _ _ (by decide)]⟩

/-- Site 2 stays on its quiet pattern throughout the interrogation.
The exit class is read at the next turn. -/
structure Turn (x y z : Row) : Prop where
  head : ∀i<2,sample x i=Hold.out false i
  middle : ∀i<6,sample y i=Hold.out false (2+i)
  tail : ∀i<3,sample z i=Hold.out false (8+i)
  ready : Ready (run z 3)
  window : Ends (run z 3) (exit (y 17) (z 17))

/-- Replacing either eastern suffix is permitted after two ticks,
then again six ticks later. No change is required. -/
theorem Guard.turn (h : Guard x) (a : Agree (run x 2) y) (b : Agree (run y 6) z) :
    Turn x y z := by
  obtain ⟨h₁,e₁,p₁⟩ := setupStrip h.1 h.2
  obtain ⟨h₂,e₂,p₂⟩ := middleStrip _ (a.on h₁) (lift a e₁ rfl)
  obtain ⟨h₃,e₃,p₃⟩ := finishStrip (y 17) _ (b.on h₂) (lift b e₂ (by cases y 17 <;> rfl))
  exact ⟨p₁,p₂,p₃,h₃,e₃⟩

theorem Turn.result (h : Turn x y z) :
    if release (y 17) (z 17) then Launch (run z 3) else Guard (run z 3) := by
  have p := h.window
  rw [exit] at p
  split <;> rename_i g <;> simp only [g,if_true,if_false] at p <;> exact ⟨h.ready,p⟩

def edited (x : Row) (a b : Bool) := run (put (run (put (run x 2) a) 6) b) 3

/-- The same two-input function with both contacts independently forced. -/
theorem Guard.edit (h : Guard x) (a b : Bool) :
    if release a b then Launch (edited x a b) else Guard (edited x a b) := by
  exact (h.turn (keep _ a) (keep _ b)).result

def fired (x : Row) := release (run x 2 17) (run x 8 17)

/-- The unedited turn obeys the same test. -/
theorem Guard.step (h : Guard x) :
    (∀i<11,sample x i=Hold.out false i) ∧
    if fired x then Launch (run x 11) else Guard (run x 11) := by
  have g := h.turn (y:=run x 2) (z:=run x 8)
    (fun _ _ => rfl) (fun _ _ => by rw [←run_add])
  constructor
  · intro i l
    by_cases u : i<2
    · exact g.head i u
    by_cases v : i<8
    · have a := g.middle (i-2) (by omega)
      rw [sample,←run_add,show 2+(i-2)=i by omega] at a
      exact a
    have a := g.tail (i-8) (by omega)
    rw [sample,←run_add,show 8+(i-8)=i by omega] at a
    exact a
  have r := g.result
  rw [←run_add] at r
  exact r

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
