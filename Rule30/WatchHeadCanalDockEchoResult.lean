import Rule30.WatchHeadCanalDockEchoWrite

/-! A generated write is the first alarm at any of the three taps.
Editing the generated tap immediately after the raw write, or
anywhere along its remaining flight, suppresses that first alarm.
The edited orbit is only a diagnostic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

variable {j : Nat}

theorem odd (n : Nat) (h : j<3) : Family n (prior j) := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact .one
  · exact .three false
  exact .five false false

private theorem rowAt (s : Deck) (m : Nat) (w : Word) :
    (sender s m w).x=board s m w := rfl

theorem child (n : Nat) (h : j<3) :
    let w := prior j
    let x := sender Three.deck (span n) w
    let k := 2*j+1
    let t := tick k+offset j
    let u := onsetAt k j
    let r := x.tap (address j)
    Trial Three.deck (span n) w j [] ∧
    x.table 2 (x.row 0)=[true,false] ∧
    x.RawMove (Fast.shape prog) (x.row 0) (onset k) ∧
    x.parse (x.row u) (3*k) [true,false]=true ∧
    x.parse (x.row (alternative j)) (3*k) [false,false]=true ∧
    x.tap (address j)+↑t=0 ∧ x.row u r=false ∧ x.row (alternative j) r=true ∧
    Tag.sample (run x.x t)=some (address j,true) ∧
    (∀ i<t, ¬detector.fires (run x.x i)) ∧ detector.fires (run x.x t) := by
  intro w x k t u r
  have f : x.Loaded prog := loaded _ _ _
  have a : x.E=launch 0 (prior j) := rfl
  have p := Three.covered j h
  have e : prior j=prior j++[] := (List.append_nil _).symm
  have g := odd n h
  obtain ⟨y,l⟩ := inspected g h e
  rw [priorSize] at l
  obtain ⟨b,c,_⟩ := issue f a
  obtain ⟨m,z,q,_⟩ := travel f a
  have v := available p (width g) (limit h n) e
  have d : x.P*u=tick w.length+offset j := by
    rw [show w.length=k from priorSize j]
    exact align _ _
  have xx := rowAt Three.deck (span n) (prior j)
  have xp : x.P=2 := rfl
  obtain ⟨o,i⟩ := v.live p (sender Three.deck (span n) (prior j)) xx xp u d
  have joined : x.P*u=t := align k j
  rw [joined] at o
  have l' : x.row u r=false := i
  have z' : x.row u r≠x.row (alternative j) r := q.1
  have b' : x.row (alternative j) r=true :=
    (Bool.eq_not_of_ne z'.symm).trans (by rw [l'];rfl)
  have t' := (accepted p (width g) (limit h n) e rfl).2.2
  rw [priorSize] at t'
  rw [←xx] at l t'
  exact ⟨y,b,c,m,z,o,l',b',l,t'⟩

theorem interruption (n : Nat) (h : j<3) (u : Nat) (l : u≤offset j) :
    let x := sender Three.deck (span n) (prior j)
    let t := tick (2*j+1)+u
    let y := flip (run x.x t) (x.tap (address j)+↑t)
    (∀ i≤offset j-u, ¬detector.fires (run y i)) ∧
    Tag.sample (run y (offset j-u))=some (address j,false) := by
  intro x t y
  obtain ⟨_,_,_,_,_,a,_,_,b,c,_⟩ := child n h
  have q : x.tap (address j)+↑(tick (2*j+1)+offset j:Nat)=0 := a
  have z : Rightmost y (run x.x t) (x.tap (address j)+↑t) := by
    constructor
    · rw [show y=flip (run x.x t) (x.tap (address j)+↑t) from rfl,flip,trial,if_pos rfl]
      cases run x.x t (x.tap (address j)+↑t) <;> decide
    intro i hi
    rw [show y=flip (run x.x t) (x.tap (address j)+↑t) from rfl,flip,trial,if_neg (by omega)]
  have f := z.after (offset j-u)
  rw [←run_add,show t+(offset j-u)=tick (2*j+1)+offset j by unfold t;omega,
    show x.tap (address j)+↑t+↑(offset j-u:Nat)=0 by unfold t;omega] at f
  change Tag.sample (run x.x (tick (2*j+1)+offset j))=some (address j,true) at b
  rw [Tag.sample] at b
  split at b
  · contradiction
  rename_i e
  rw [Option.some.injEq,Prod.mk.injEq] at b
  have m := Bool.eq_not_of_ne f.1
  rw [b.2] at m
  refine ⟨?_,by rw [Tag.sample,Tag.same f.2,if_neg e,b.1,m];rfl⟩
  intro i hi v
  by_cases r : i=offset j-u
  · subst i
    exact Bool.false_ne_true ((necessary v).1.1.symm.trans m)
  have g := z.after i
  rw [←run_add] at g
  apply c (t+i) (by unfold t;omega)
  rw [matchesAt] at v ⊢
  intro d
  exact (g.2 _ (by unfold t;omega)).symm.trans (v d)

theorem afterWrite (n : Nat) (h : j<3) :
    let x := sender Three.deck (span n) (prior j)
    let t := tick (2*j+1)
    let y := flip (run x.x t) (-↑(offset j))
    (∀ i≤offset j, ¬detector.fires (run y i)) ∧
    Tag.sample (run y (offset j))=some (address j,false) := by
  intro x t y
  obtain ⟨_,_,_,_,_,a,_⟩ := child n h
  have g := interruption n h 0 (Nat.zero_le _)
  have e : x.tap (address j)+↑(tick (2*j+1))= -↑(offset j) := by
    change x.tap (address j)+↑(tick (2*j+1)+offset j:Nat)=0 at a
    omega
  dsimp only at g
  change (∀ i≤offset j, ¬detector.fires
    (run (flip (run x.x t) (x.tap (address j)+↑t)) i)) ∧
    Tag.sample (run (flip (run x.x t) (x.tap (address j)+↑t)) (offset j))=some (address j,false) at g
  rw [show x.tap (address j)+↑t= -↑(offset j) from e] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
