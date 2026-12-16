import Rule30.PentaLeverLaunch

/-! The guard and timing-stripe argument of HiddenTileBalanceCapture
and HiddenTileBalanceCode now covers the undisturbed carrier as well
as an active pulse with too many ones. -/
namespace Rule30.HiddenTile.Balance.Lever
open Ruler (frame)
open Pace Pace.Piece
set_option Elab.async false
variable {a : Bool} {k t : Nat} {w : List Bool}

theorem positive (h : w.count true<k) :
    detector.fires (run (panel false k w) (arrival w)) := by
  have e := pulse k w
  rw [covered h] at e
  have g := e.travel.word
  have l := shape w (17*(w.count true+1))
  rw [←Ruler.add,l.1,l.2.1,show 68+(7140*w.length+170*w.count true+68*(17*(w.count true+1)))=
    arrival w by unfold arrival;omega,
    show launch k w.length-↑(8280*w.length+78*(17*(w.count true+1)))=
      -12-↑(arrival w) by unfold arrival launch port time;omega] at g
  rw [fires]
  intro i hi
  rw [east _ _ _ _ _ (by unfold port time arrival;omega)]
  exact g i hi

theorem slice (h : a=true ∨ k≤w.count true) (ht : t<time k w.length) :
    ∃ j p rest, Cold (frame (source a k w) t) j p (rest++tail) ∧
      j-↑(width rest)=port k w.length+158 ∧ 56≤j+↑t ∧
      (p+offset rest)%17=t%17 := by
  have l := shape w (17*k)
  have e := (layout k w).1
  have f : offset (line k w)%17=0 := l.2.2
  have room : 56≤launch k w.length+↑t := by unfold launch port time;omega
  by_cases g : a=true
  · subst a
    exact ⟨_,_,line k w,resting k w t,e,room,by omega⟩
  have fa : a=false := by simpa using g
  subst a
  by_cases b : t<68
  · exact ⟨_,_,line k w,(approach k w t (by omega)).1,e,room,by omega⟩
  have z : k≤w.count true := h.resolve_left g
  have u : time k w.length≤68+ticks (line k w) := by unfold time line;omega
  have p : Hot (frame (source false k w) 68) (launch k w.length) (line k w++tail) := pulse k w
  obtain ⟨j,q,r,c,v,y,o⟩ := p.slice (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at c
  unfold port at *
  exact ⟨j,q,r,c,by omega,by omega,by omega⟩

theorem buffer (h : a=true ∨ k≤w.count true) (ht : t<time k w.length) :
    Cold (frame (source a k w) t) (port k w.length+158) t tail := by
  obtain ⟨j,p,r,c,e,_,f⟩ := slice h ht
  rw [←e]
  exact c.endOf.phase_eq f

theorem lower (h : a=true ∨ k≤w.count true) (ht : t<time k w.length) (i : Nat) (hi : i<13) :
    frame (panel a k w) t (port k w.length+↑i)=lane false t (↑i-2) := by
  rw [east _ _ _ _ _ (by omega)]
  have z := lowBits ⟨t%17,by omega⟩ ⟨i,hi⟩
  dsimp only [body,lane] at z
  rw [Nat.mod_mod,clock_mod] at z
  have g := buffer h ht
  simp only [tail,Cold,phase,Nat.add_zero] at g
  rw [lane,←z]
  split
  · rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)-
      ↑(span middle)+↑(76+i) by change _=port k w.length+158-78-78-78+_;omega]
    exact g.2.2.1 _ (by change 76+i<78;omega)
  rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)+↑(i-2) by
    change _=port k w.length+158-78-78+_;omega]
  exact g.2.1 _ (by change i-2<78;omega)

theorem shield (h : a=true ∨ k≤w.count true) (ht : t<time k w.length) :
    Gate.Cold (frame (panel a k w) t) (port k w.length) t := by
  have g := lower h ht 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at g
  have z := lower h ht 1 (by decide)
  simp only [Int.natCast_one] at z
  rw [Gate.Cold,g,z]
  exact ⟨rfl,rfl⟩

theorem before (h : a=true ∨ k≤w.count true) (ht : t<time k w.length) :
    ¬detector.fires (run (panel a k w) t) := by
  rw [fires]
  intro hit
  by_cases l : t+12≤time k w.length
  · obtain ⟨j,p,r,c,e,f,_⟩ := slice h ht
    apply c.clear (-12-↑t) (by
      rw [width_append,show width tail=234 by decide]
      unfold port at e;omega) (by omega)
    intro i hi
    rw [←east a k w t _ (by unfold port;omega)]
    exact hit i hi
  let u := time k w.length-t
  have sm : 0<u ∧ u<12 := by unfold u;omega
  apply close ⟨u,sm.2⟩ sm.1
  intro i hi
  change i.val≤u at hi
  have z := hit (12-i.val) (by omega)
  rw [show (-12:Int)-↑t+↑(12-i.val)=port k w.length+↑(u-i.val) by unfold port u at *;omega,
    lower h ht _ (by omega)] at z
  have g : t%17=(17-u)%17 := by unfold u time at *;omega
  change lane false (17-u) (↑(u-i.val)-2)=mark.testBit (12-i.val)
  unfold lane clock at z ⊢
  rwa [g] at z

theorem trace (h : a=true ∨ k≤w.count true) (t u : Nat) (e : t+u=time k w.length) :
    ∀ i : Nat, frame (panel a k w) t (port k w.length-↑i-1)=Station.rewind t u i := by
  induction t generalizing u with
  | zero =>
    intro i
    rw [Ruler.origin,panel,if_pos (by omega),board,if_pos (by omega),show u=time k w.length by omega,
      show (port k w.length-(port k w.length-↑i-1)-1).toNat=i by omega]
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact Station.recover (shield h (by omega)) (y:=Station.rewind (t+1) u) z

theorem stripe (h : a=true ∨ k≤w.count true) (u : Nat) (i : Int) (hi : i≤ -7) :
    run (panel a k w) (time k w.length+u) i=decide (i%2=1) := by
  induction u generalizing i with
  | zero =>
    have z := trace h (time k w.length) 0 rfl (-i-1).toNat
    rw [frame,port,show -↑(time k w.length)-↑(-i-1).toNat-1+↑(time k w.length)=i by omega,
      Station.rewind,Station.target] at z
    rw [Nat.add_zero,z]
    by_cases e : i%2=1
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  | succ u ih =>
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=1 by omega),
      decide_eq_true (show (i+1)%2=1 by omega)]
    rfl

theorem silent (h : a=true ∨ k≤w.count true) (t : Nat) : ¬detector.fires (run (panel a k w) t) := by
  by_cases early : t<time k w.length
  · exact before h early
  rw [fires]
  intro bad
  have f := bad 5 (by decide)
  have g := stripe h (t-time k w.length) (-7) (by decide)
  rw [show time k w.length+(t-time k w.length)=t by omega] at g
  rw [frame,show (-12:Int)-↑t+↑(5:Nat)+↑t= -7 by omega,g] at f
  exact Bool.false_ne_true f.symm

theorem exact (a : Bool) (k : Nat) (w : List Bool) :
    detector.eventually (panel a k w) ↔ a=false ∧ w.count true<k := by
  constructor
  · rintro ⟨t,h⟩
    have g : ¬(a=true ∨ k≤w.count true) := fun z => silent z t h
    simp at g
    exact g
  rintro ⟨rfl,h⟩
  exact ⟨_,positive h⟩

end Rule30.HiddenTile.Balance.Lever
