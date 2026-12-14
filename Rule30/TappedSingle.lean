import Rule30.TappedExample

namespace Rule30.Ruler.Tapped.Flow.Demo
open Six.Route.Wide

theorem high_repeat {k l : Nat} (e : k%8192=l%8192) :
    ∀ i≥address 6, phase k i=phase l i := by
  intro i hi
  have lt : site (ruler.tap 13)<i := Int.lt_of_lt_of_le (Tapped.order ruler
    (a:=2*6) (by decide : 2*6<13)) hi
  have r (k : Nat) : phase k i=phase (k%8192) i := by
    have h := ruler.intact 13 (k/8192) (384*(k%8192)) i lt
    rw [spacing,show 384*2^13*(k/8192)+384*(k%8192)=384*k by
      rw [show 2^13=8192 by decide];omega] at h
    exact h
  rw [r k,r l,e]

theorem lower : address 6= -27 := by rw [address,position _ (by decide)];rfl
theorem active : address 4= -18 := by rw [address,position _ (by decide)];rfl

theorem comparison :
    ∀ i≥address 6, phase 5063 i=Channel.flipAt (phase 6855) (address 4) i := by
  have a : Band (phase 5063) (shift 39) := shift_at 39 (by decide)
  have b : Band (phase 6855) (shift 53) := shift_at 53 (by decide)
  have check : ∀ i : Fin 60, 13≤i.val → (shift 39).testBit i.val =
      if i.val=22 then !(shift 53).testBit i.val else (shift 53).testBit i.val := by
    decide +kernel
  rw [lower,active]
  intro i hi
  by_cases lt : i<20
  · let k : Fin 60 := ⟨(i+40).toNat,by omega⟩
    have c := check k (by dsimp only [k];omega)
    rw [a.body _ k.isLt,b.body _ k.isLt,show -40+↑k.val=i by dsimp only [k];omega] at c
    simp only [
      show (k.val=22)=(i= -18) by dsimp only [k];apply propext;omega] at c
    exact c
  rw [Channel.flipAt,if_neg (by omega),a.tail _ (by omega),b.tail _ (by omega)]

theorem one (d : Nat) :
    let x := rowAt (32*d+11)
    let y := rowAt (32*d+30)
    ∀ i≥address 6, ready y 4 i=Channel.flipAt (ready x 4) (address 4) i := by
  dsimp only
  rw [ready4 _ true (by simp),ready4 _ false (by simp)]
  intro i hi
  rw [high_repeat (l:=5063) (by omega) i hi,comparison i hi]
  rw [Channel.flipAt,Channel.flipAt,high_repeat (k:=6599+8960*(32*d+11)) (l:=6855)
    (by omega) i hi]

theorem preceding (m : Nat) : (issue (rowAt m) 3).active=false := by
  have p : issue (rowAt m) 3=issue (phase 36) 3 :=
    ((replay on (35*m)).2.2 3 (by decide)).1
  rw [p,run_fixed on (by decide : 3≤4),fixed,
      show frame (phase 36) (tick 3)=phase 519 by simp only [phase,←add,tick,freq],entry.2.2.2]

theorem orbit (m : Nat) : rowAt m=phase (36+8960*m) := by
  rw [rowAt,round,phase_step,show 4^4*(35*m)=8960*m by omega]

theorem fresh (m : Nat) :
    ready (rowAt m) 3 (address 4) ≠ state (rowAt m) 4 (address 4) ∧
    state (rowAt m) 4 (address 4)=ready (rowAt m) 4 (address 4) := by
  have a := preceding m
  rw [orbit] at a ⊢
  have h := (performed (36+8960*m) 3).2.2.2
  rw [a] at h
  refine ⟨?_,(performed _ 4).1.symm⟩
  rw [show 4=3+1 by decide,h];simp

theorem finishes (m : Nat) (b : Bool) (h : m%32=if b then 30 else 11) :
    state (rowAt m) 5=write (ready (rowAt m) 4) 4 5 := by
  have p := issue4 m b h
  rw [orbit] at p ⊢
  obtain ⟨_,_,e,_,f⟩ := read_mark (36+8960*m) 4
  rw [e,p] at f
  exact f

theorem outcome (m : Nat) (b : Bool) (h : m%32=if b then 30 else 11) :
    let x := rowAt m
    let w := ready x 4
    let y := state x 5
    y (other 4)=(w (other 4) ^^ b) ∧ y (address 5)=(w (address 5) ^^ !b) ∧
      (inspect y 5).active=(!b) ∧ Performs y 5 := by
  have p := issue4 m b h
  have q := issue5 m b h
  dsimp only
  rw [orbit] at p q ⊢
  have u := (performed (36+8960*m) 4).2.2
  rw [p] at u
  refine ⟨u.1,u.2,?_,?_⟩
  · change (issue _ 5).active=_
    rw [q];cases b <;> rfl
  rw [current]
  exact real _ _

/-- Compare two natural rounds, then replace just the one physical
output cell in a diagnostic copy. The two gate outcomes and the
following choice agree with the second round under this one edit. -/
theorem relay (d : Nat) :
    let x := rowAt (32*d+11)
    let y := rowAt (32*d+30)
    let z := Channel.flipAt (ready x 4) (-18)
    let v := write z 4 5
    ready x 3 (address 4)≠state x 4 (address 4) ∧
    ready y 3 (address 4)≠state y 4 (address 4) ∧
    (∀ i≥(-27:Int), ready y 4 i=z i) ∧
    state x 5 (other 4)≠v (other 4) ∧
    state x 5 (address 5)≠v (address 5) ∧
    (issue x 5).active=true ∧ (inspect v 5).active=false ∧
    Performs (state x 5) 5 ∧ Performs v 5 := by
  let x := rowAt (32*d+11)
  let y := rowAt (32*d+30)
  let z := Channel.flipAt (ready x 4) (-18)
  let v := write z 4 5
  have p : ∀ i≥address 6, ready y 4 i=z i := by
    intro i hi
    have a := one d i hi
    rw [active] at a
    exact a
  have a : ∀ i≥address 6, state y 5 i=v i := by
    rw [show y=rowAt (32*d+30) from rfl,finishes _ true (by simp)]
    exact same p _
  have u := outcome (32*d+11) false (by simp)
  have w := outcome (32*d+30) true (by simp)
  have h := same_step (j:=5) a
  have lt : address 6<address 5 ∧ address 5<other 4 ∧ other 4<address 4 :=
    ⟨Int.lt_trans (order 5).1 (order 5).2,order 4⟩
  have other_eq : ready y 4 (other 4)=ready x 4 (other 4) := by
    rw [p _ (by omega),show z=Channel.flipAt (ready x 4) (-18) from rfl,←active,
      Channel.flipAt,if_neg (by omega)]
  have high_eq : ready y 4 (address 5)=ready x 4 (address 5) := by
    rw [p _ (by omega),show z=Channel.flipAt (ready x 4) (-18) from rfl,←active,
      Channel.flipAt,if_neg (by omega)]
  refine ⟨(fresh _).1,(fresh _).1,?_,?_,?_,u.2.2.1,?_,u.2.2.2,h.2.mp w.2.2.2⟩
  · rw [lower] at p
    exact p
  · change state x 5 (other 4)≠v (other 4)
    rw [←a _ (by omega)]
    have g : state x 5 (other 4)=(ready x 4 (other 4) ^^ false) := u.1
    have f : state y 5 (other 4)=(ready y 4 (other 4) ^^ true) := w.1
    rw [g,f,other_eq];simp
  · change state x 5 (address 5)≠v (address 5)
    have g : state x 5 (address 5)=(ready x 4 (address 5) ^^ !false) := u.2.1
    have f : state y 5 (address 5)=(ready y 4 (address 5) ^^ !true) := w.2.1
    rw [←a _ (by omega),g,f,high_eq];simp
  change (inspect v 5).active=false
  rw [←h.1]
  exact w.2.2.1

end Rule30.Ruler.Tapped.Flow.Demo
