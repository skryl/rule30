import Rule30.DoubleTapeStationStream

/-! Separate any two candidate checkpoints by comparing a short
stock signature. The only possible false overlap is 101 ticks.
The east heads in the two phases expose different forced cells
at that time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

variable {x : Row} {a b c p q r : Bool} {t : Nat}

theorem Feed.prefix (d : Feed x b p) (h : Signal x a q) (t : Nat) (lt : t≤151)
    (j : Int) (lo : -308≤j) (hi : j< -299) : frame x t j=stock t j := by
  rw [shield.high x t j lo]
  by_cases early : t<delay p q
  · have bound : delay p q≤83 := by cases p <;> cases q <;> decide
    rw [←Nat.zero_add t,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => d.pre _ (by omega))
  have room : 198≤start p q := by cases p <;> cases q <;> decide
  have e := ((d.first h).1.right 16).2 (t-delay p q) (by omega) j (by omega)
  rwa [←add,show delay p q+(t-delay p q)=t by omega] at e

private theorem distinguish (t : Fin 101) :
    (∀ i : Fin 9, bit (-213+i.val+11*t.val)=bit (-213+i.val+t.val)) → t.val=0 := by
  decide +revert +kernel

theorem prefixGap (lt : t≤151)
    (early : ∀ j : Int, -308≤j → j< -299 → frame x t j=stock t j)
    (later : ∀ i : Int, -308≤i → i< -22 → run x t i=stock 0 i) :
    t=0 ∨ t=101 := by
  have eq : t%101=0 := by
    apply distinguish ⟨t%101,by omega⟩
    intro i
    have v := early (-308+i.val) (by omega) (by omega)
    rw [frame,later _ (by omega) (by omega),stock,stock] at v
    dsimp only
    exact (bit.same (j:=95+(-308+i.val)+11*t) (by omega)).trans
      (v.symm.trans (bit.same (by omega)))
  omega

theorem Feed.gap (d : Feed x b p) (h : Signal x a q)
    (pos : 0<t) (lt : t≤151) (other : Feed (run x t) c r) : t=101 := by
  have u := prefixGap lt (d.prefix h t lt) (by
    intro i lo hi
    rw [other _ lo (by omega),layout,if_pos hi])
  omega

private def variableHead : Class := ⟨9,1,282⟩

set_option maxHeartbeats 2000000 in
private theorem tip (i : Fin (variableHead.count*2^8)) :
    0<Quick.clear (variableHead.extend i) (variableHead.width+8) 8 ∧
    (evolve (variableHead.extend i) 8).testBit 0=false := by decide +revert +kernel

private theorem last (h : Lane .right x 93 (-119)) : frame x 8 (-123)=false := by
  have g : Guard variableHead x (-123) := by
    refine ⟨0,by decide,?_⟩
    intro i hi
    change i<9 at hi
    change x _=(282:Nat).testBit i
    by_cases small : i<4
    · rw [h.early _ (by omega)]
      have eq (j : Fin 4) : stock 93 (-123+j.val)=(282:Nat).testBit j.val := by
        decide +revert +kernel
      exact eq ⟨i,small⟩
    have eq (j : Fin 5) : Form.right.word.testBit j.val=(282:Nat).testBit (4+j.val) := by
      decide +revert +kernel
    have e := (h.2.1.1 (i-4) (by change _<5;omega)).trans (eq ⟨i-4,by omega⟩)
    dsimp only at e
    rwa [show (-119:Int)+↑(i-4:Nat)= -123+↑i by omega,show 4+(i-4)=i by omega] at e
  obtain ⟨i,f⟩ := g.extend 8
  have e := (Quick.reveal f 8 0 (tip i).1).trans (tip i).2
  rwa [Int.natCast_zero,Int.add_zero] at e

private theorem shape (p q : Bool) :
    if result p q then
      delay p q+10*(rounds p q-20)=102 ∧
      -308+(start p q:Int)-9*↑(rounds p q-20:Nat)= -117
    else delay p q=83 ∧ start p q=198 := by decide +revert +kernel

theorem Feed.phase101 (d : Feed x b p) (h : Signal x a q) :
    run x 101 (-21)=false ∨ (run x 101 (-22)=false ∧ result p q=false) := by
  have f := (d.first h).1
  have e := shape p q
  split at e
  · left
    have bound : delay p q≤83 := by cases p <;> cases q <;> decide
    have r := (f.right (rounds p q-20)).2 (101-delay p q) (by omega) (-122) (by omega)
    rw [←add,show delay p q+(101-delay p q)=101 by omega,←shield.high _ _ _ (by decide),
      frame,show (-122:Int)+↑(101:Nat)= -21 by decide] at r
    exact r.trans (by decide)
  right
  rename_i ne
  rw [e.1,e.2] at f
  have v := (f.right 1).1
  rw [←add] at v
  have g := last v
  rw [←add,←shield.high _ _ _ (by decide),frame] at g
  exact ⟨g,Bool.eq_false_iff.mpr ne⟩

theorem Feed.separate (d : Feed x b p) (h : Signal x a q)
    (pos : 0<t) (lt : t≤151) (other : Feed (run x t) c r) :
    r=false ∧ result p q=false := by
  have eq := d.gap h pos lt other
  subst t
  obtain ⟨v,g⟩ := other.read
  rcases d.phase101 h with b|⟨b,k⟩
  · exact False.elim (Bool.false_ne_true (b.symm.trans g))
  exact ⟨v.symm.trans b,k⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
