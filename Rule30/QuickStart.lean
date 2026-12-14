import Rule30.QuickPorts

/-!
Use the period-seven Watched background for the first 37 ticks.
An exact prefix calculation then identifies the new frame and all
remaining storage. Higher input bits are unrestricted.
-/
namespace Rule30.Quick.Route

def sweep (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => Watched.tick (Watched.clock t) (sweep z t)

abbrev Clear (x d : Nat) :=
  (d%4=0 → x.testBit 0=false) ∧
  ∀ w : Bool, ¬∀ i : Fin (back w+3), x.testBit (start w-1+i.val)=(bits w).testBit i.val

abbrev Frame (z : Nat) (w : Bool) :=
  ∀ i : Fin (spot w), z.testBit i.val=wall 0 (spot w-1-i.val)

def logic (w a b : Bool) := if w then a && b else a ^^ b

abbrev Finish (z : Nat) (w a b : Bool) :=
  Frame z w ∧ Ready (z >>> spot w) ∧ enable (z >>> spot w)=true ∧
    operand (z >>> spot w)=logic w a b

def store (x : Nat) (w : Bool) := sweep x 37 >>> spot w

def Prepared (x : Nat) (w a b : Bool) :=
  (∀ d : Fin 37, Clear (sweep x d.val) d.val) ∧ Finish (sweep x 37) w a b

private theorem window {x y n d : Nat} (h : Agree x y (n+d)) :
    Agree (sweep x d) (sweep y d) n := by
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    rw [sweep,sweep]
    exact (ih (n:=n+1) (by rw [show n+1+d=n+(d+1) by omega];exact h)).tick _

variable {x y : Nat} {w a b : Bool}

theorem Prepared.transfer (p : Prepared y w a b) (h : Agree x y 57) : Prepared x w a b := by
  have q (d : Nat) (hd : d≤37) : Agree (sweep x d) (sweep y d) 20 :=
    window (h.smaller (by omega))
  constructor
  · intro d
    obtain ⟨c,s⟩ := p.1 d
    have e := q d.val (by omega)
    refine ⟨fun r => (e 0 (by decide)).trans (c r),?_⟩
    intro v g
    apply s v
    intro i
    rw [←e (start v-1+i.val) (by
      have u : start v+back v≤15 := by cases v <;> decide
      omega),g]
  have e := q 37 (by decide)
  have k : spot w≤15 := by cases w <;> decide
  have m : Agree (store x w) (store y w) 5 := by
    intro i hi
    rw [store,store,Nat.testBit_shiftRight,Nat.testBit_shiftRight,e _ (by omega)]
  obtain ⟨f,r,u,v⟩ := p.2
  refine ⟨fun i => (e i.val (by omega)).trans (f i),m.ready (by decide) r,
    (m 0 (by decide)).trans u,?_⟩
  change operand (store x w)=_
  unfold operand
  rw [m 2 (by decide),m 3 (by decide),m 4 (by decide)]
  exact v

theorem Prepared.atTime (p : Prepared x w a b) (t : Nat) (ht : t≤37) :
    run (Watched.state 0 x) t=Watched.state t (sweep x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),Watched.one t _ (p.1 ⟨t,by omega⟩).1,sweep]

theorem Prepared.quiet (p : Prepared x w a b) (t : Nat) (ht : t<37) (v : Bool) :
    ¬(port v).fires (run (Watched.state 0 x) t) := by
  rw [seen,p.atTime t (by omega)]
  intro z
  apply (p.1 ⟨t,ht⟩).2 v
  intro i
  have e := z i
  have k : 1≤start v := by cases v <;> decide
  rw [show (↑(start v):Int)+↑i.val=1+↑(start v-1+i.val:Nat) by omega,Watched.right] at e
  exact e

private theorem sameWall (w : Bool) (i : Int) (hi : i≤0) :
    Watched.wall 37 i=wall 0 (↑(spot w)-i:Int).toNat := by
  have p : ∀ v : Bool, ∀ j : Fin 7,
      (Watched.trace j.val).testBit 1=wall 0 (spot v+(7-j.val)%7) := by decide +kernel
  have e := p w ⟨(i%7).toNat,by omega⟩
  have k : 8≤spot w := by cases w <;> decide
  rw [Watched.wall,show 37%4=1 by decide,e]
  unfold wall
  rw [show slot (spot w+(7-(i%7).toNat)%7)=slot (↑(spot w)-i:Int).toNat by
    unfold slot; rw [if_neg (by omega),if_neg (by omega)];omega]

theorem Frame.mount {z : Nat} (f : Frame z w) :
    Mounted (Watched.state 37 z) w (z >>> spot w) := by
  intro i
  rw [row]
  by_cases u : ↑(spot w)+i≤0
  · rw [Watched.left _ _ u,sameWall _ _ u,left _ _ (by omega),
      show (↑(spot w)-(↑(spot w)+i):Int).toNat=(-i).toNat by omega]
  by_cases v : i≤0
  · let j := (↑(spot w)+i-1).toNat
    have a := f ⟨j,by unfold j;omega⟩
    change z.testBit j=wall 0 (spot w-1-j) at a
    rw [show spot w-1-j=(-i).toNat by unfold j;omega] at a
    rw [Watched.state,if_neg u,left _ _ v]
    exact a
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [show (↑(spot w):Int)+(1+↑j)=1+↑(spot w+j:Nat) by omega,
    Watched.right,right,Nat.testBit_shiftRight]

theorem Prepared.mount (p : Prepared x w a b) :
    Mounted (run (Watched.state 0 x) 37) w (store x w) := by
  rw [p.atTime _ (by decide)]
  exact Frame.mount p.2.1

theorem Prepared.ready (p : Prepared x w a b) : Ready (store x w) := p.2.2.1

theorem Prepared.enabled (p : Prepared x w a b) : enable (store x w)=true := p.2.2.2.1

theorem Prepared.input (p : Prepared x w a b) : operand (store x w)=logic w a b := p.2.2.2.2

end Rule30.Quick.Route
