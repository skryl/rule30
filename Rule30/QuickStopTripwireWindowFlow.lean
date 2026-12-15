import Rule30.QuickStopTripwireWindowCheck

/-! The east boundary can be chosen again at each tick.
No consistency condition on cells beyond that boundary is used. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

def boundary (b : Bool) (t : Nat) := if b then edge t else 31

def Follows (y : Nat → Row) (b : Bool) :=
  ∀t<limit b, ∀i : Int, i≤↑(boundary b (t+1)) → y (t+1) i=step (y t) i

theorem ordinary (x : Row) (b : Bool) : Follows (run x) b := by
  intro _ _ _ _
  rfl

private theorem restore (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

variable {y : Nat → Row} {b : Bool} {x : Row} {m : Fin 6}

theorem flow (a : Ready (rail 0) (frame b 0) (move (y 0))) (f : Follows y b)
    {t : Nat} (v : t≤limit b) : Ready (rail t) (frame b t) (move (y t)) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    have e := ih (by omega)
    rw [←restore] at e
    obtain ⟨p,d,r⟩ := propagation b ⟨t,v⟩
    change (frame b (t+1)).width≤32 at d
    have w : (frame b (t+1)).width≤boundary b (t+1)+1 := by
      cases b
      · exact d
      exact r rfl
    have h := e.tick p (by exact Nat.le_trans d (by decide))
    have g (i : Int) (l : i-1≤↑(boundary b (t+1))) :
        move (y (t+1)) i=step (move (y t)) i := by
      rw [move,f t v _ l]
      simp only [step,move,show i-1+1=i+1-1 by omega]
    obtain ⟨i,u⟩ := h.2
    refine ⟨fun j => by rw [g _ (by omega),h.1],i,?_⟩
    rw [←u]
    apply Twenty.equal_mod
    intro j l
    rw [low_bit _ (by omega),g _ (by omega),low_bit _ (by omega)]

def Shows (x : Row) (z : Nat) :=
  (∀i : Nat,x (-↑i)=(field 0 i).1) ∧ low (move x)%2^31=z

theorem Shows.ready (a : Shows x (packet m)) :
    Ready (rail 0) (frame true 0) (move x) := by
  obtain ⟨u,d⟩ := Stop.append (low (move x)) 31
  rw [a.2] at d
  obtain ⟨w,l,k⟩ := entrance m u
  refine ⟨?_,⟨_,l⟩,by rw [w,k];exact d⟩
  intro i
  unfold move rail
  rw [show -(i:Int)-1= -↑(i+1:Nat) by omega,a.1]

theorem repeated (a : Displays x .one) (c : select (pins x)=.eleven)
    (n : target (pins (run x 22))=.eleven) : Shows x normal := by
  have h := a.1.start
  rw [target,a.2,advance,c] at h
  obtain ⟨i,r⟩ := h.2
  rw [input.1] at r
  refine ⟨a.1.1.1,?_⟩
  rcases cover i with g|⟨w,l,k⟩
  · rw [←r,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 31≤32))] at g
    exact g
  have q : Ready (rail 0) (frame false 0) (move (run x 0)) :=
    ⟨h.1,⟨_,l⟩,by rw [w,k];exact r⟩
  obtain ⟨j,u⟩ := (flow q (ordinary x false) (t:=22) (by decide)).2
  obtain ⟨v,z⟩ := obstruction j
  exact False.elim (z ((exactPins _ v u).2.symm.trans n))

end Rule30.Quick.Stop.Free.Tripwire.Window
