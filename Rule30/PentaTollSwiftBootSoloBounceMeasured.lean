import Rule30.PentaTollSwiftBootSoloBounceShared

/-! For the two initial values of X, the only measurements needed
are raw levels at site 220 on two finite cones. The phase, emissions,
queue and reversal reports are consequences of those levels. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {x y : Trace} {n : Nat}

theorem agree (h : Live x) (g : Live y) (p : ∀i,i<n → x.pickup i=y.pickup i)
    (seed : List Bool) : Valid x 0 seed n ↔ Valid y 0 seed n := by
  have q (j : Nat) (l : j≤n) : phase x j=phase y j := by
    induction j with
    | zero => rw [initial,initial]
    | succ j ih => rw [next,next,p j (by omega),ih (by omega)]
  have f (j : Nat) (l : j<n) : send x j=send y j := by
    rw [h.output,g.output,q _ (by omega),p _ l]
  have t (j : Nat) (l : j≤n) : pending x 0 seed j=pending y 0 seed j := by
    induction j with
    | zero => rw [pending,pending]
    | succ j ih => rw [pending,pending,ih (by omega),f _ (by omega)]
  constructor <;> intro a i l
  · rw [←t _ (by omega),←p _ (by omega)]
    exact a i l
  rw [t _ (by omega),p _ (by omega)]
  exact a i l

def recorded (raw : List Bool) : Trace :=
  let v : Trace := ⟨fun i=>!raw[i]?.getD false,fun _=>false,fun _=>false,fun _=>false⟩
  ⟨v.pickup,fun i=>!v.pickup i,fun i=>phase v i && v.pickup i,
    fun i=>!phase v i && !v.pickup i⟩

theorem record (raw : List Bool) : Live (recorded raw) := by
  let v : Trace := ⟨fun i=>!raw[i]?.getD false,fun _=>false,fun _=>false,fun _=>false⟩
  have f (j : Nat) : phase (recorded raw) j=phase v j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [next,ih];rfl
  intro j
  rw [f]
  exact ⟨rfl,rfl,rfl⟩

def readings (b : Bool) :=
  if b then [true,true,false,true,true,false,true,true,true]
  else [false,true,true,false,true,true,true]

theorem checkZero : Valid (recorded (readings true)) 0 (Transfer.word 0 0) 9 := by
  intro j l
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem checkOne : Valid (recorded (readings false)) 0 (Transfer.word 1 0) 7 := by
  intro j l
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def Measured (w : List Bool) :=
  ∀b : Bool,∀i,i<(readings b).length →
    run ((station true).trial (readings b).length b w) (69537*i) 220=(readings b)[i]?.getD false

theorem shared {w : List Bool} (h : Measured w) : Shared w := by
  have r (b : Bool) (i : Nat) (l : i<(readings b).length) :
      (traceOn true b w).pickup i=(recorded (readings b)).pickup i := by
    rw [←(same true b w _ i l).1]
    exact congrArg Bool.not (h b i l)
  constructor
  · apply (test _ _ _ _ _).mpr
    exact (agree (live true true w) (record _) (n:=9) (r true) _).mpr checkZero
  apply (test _ _ _ _ _).mpr
  exact (agree (live true false w) (record _) (n:=7) (r false) _).mpr checkOne

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
