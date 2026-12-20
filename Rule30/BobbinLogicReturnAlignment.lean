import Rule30.BobbinLogicReturnCover

/-! If positive extensions of each flank act like powers of the
repetition unit, the inverse-power condition is impossible. This
includes arbitrary starting offsets on either side of a unary run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
open Action (act below rep)
open Energy (mass)
set_option Elab.async false

theorem embedded {f : Format} (p : 0<mass f.u)
    {x y : Tape} {a b : Nat}
    (i : Same (x++f.l) (rep f.u a)) (j : Same (f.r++y) (rep f.u b))
    (h : Nat) : ¬Counts f h := by
  intro c
  let m := 5^h*(a+b+1)
  have k : a+b+1≤m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le k
  have q : Quiet (rep f.u m) h := repeatQuiet _ _ _
  let z := x++residual f h m++y++rep f.u (1+d)
  have l : Same z [] := by
    intro s
    obtain ⟨r,e⟩ := surject (rep f.u (1+d)) s
    obtain ⟨t,w⟩ := surject (rep f.u b) r
    obtain ⟨u,v⟩ := surject f.l t
    have step : act f.l (act x s)=act (rep f.u m) (act f.l u) := by
      rw [←Action.append,i,←e,←w,v,←Action.append,←Action.append,g,
          show a+b+1+d=b+(1+d)+a by omega,Action.rep.add _ (b+(1+d)) a, Action.rep.add _ b (1+d),List.append_assoc]
    have res := (backward c q u (act x s)).mpr step
    rw [Format.word,rep,List.append_nil,Action.append,v] at res
    rw [show z=x++residual f h m++y++rep f.u (1+d) from rfl,
        Action.append,Action.append,Action.append,res,←Action.append f.r y,j,w,e,Action.none]
  have a := l.vanishes
  rw [Energy.mass.join,Energy.mass.repEq] at a
  have := Nat.mul_pos (show 0<1+d by omega) p
  omega

theorem aligned {f : Format} (p : 0<mass f.u) {k : Nat}
    (e : Same (f.r++f.l) (rep f.u k)) (h : Nat) : ¬Counts f h :=
  embedded p e e h

theorem offset (p : Digit) (w : Tape) (u : 0<mass w) (a b h : Nat) :
    ¬Counts ⟨p,rep w a,w,rep w b⟩ h := by
  apply aligned (k:=b+a) u
  rw [Action.rep.add]
  exact Same.refl _

theorem exampleBoth (p : Digit) (h : Nat) :
    ¬Counts ⟨p,[4],[0],[0]⟩ h := by
  apply witness _ [0,3,0,1,2] [0,4,0,2,2] 2
  all_goals decide +revert +kernel

theorem exampleOne (p : Digit) (h : Nat) :
    ¬Counts ⟨p,[],[0],[0]⟩ h := by
  apply witness _ [4,0,2] [4,0,2] 2
  all_goals decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
