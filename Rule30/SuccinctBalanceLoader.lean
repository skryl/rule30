import Rule30.SuccinctBalanceSeed

/-! One binary string for a finite change to two fixed backgrounds.
An enable bit, a self-delimiting table and the ordinary binary address
suffice. The detector signals that a bit was selected. It does not
signal that the selected bit was high. -/
namespace Rule30.Succinct.Charge
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3200
attribute [local irreducible] Rule30.run

def encode (v : Word) (a : List Bool) (b : Bool) := b :: (v.code++a)

def machine : Loader where
  left := westSide
  right := eastSide
  compile
    | [] => ⟨0,.lit []⟩
    | b::z =>
      match Word.parse z.length z with
      | none => ⟨0,.lit []⟩
      | some (v,a) => seed (pad v (address a)) (address a) b

theorem cost (v : Word) (a : List Bool) (b : Bool) :
    (encode v a b).length=v.code.length+a.length+1 := by
  simp [encode]

theorem parsed (v : Word) (a : List Bool) (b : Bool) :
    machine.compile (encode v a b)=seed (pad v (address a)) (address a) b := by
  simp only [machine,encode,Word.parse_ok v a (v.code++a).length (by simp)]

theorem installed (v : Word) (a : List Bool) (b : Bool) :
    machine.explicit.row (encode v a b)=board v a b := by
  rw [←Loader.equal,Loader.install,parsed]
  exact same _ _ _

def detector : Detector :=
  ⟨-480,List.ofFn (fun i : Fin 12 => Tile.Mark.symbol.testBit (11-i.val)),
    by intro h; have e := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at e;omega⟩

theorem detects (x : Row) : detector.fires x ↔ Tile.fires x := by
  have d : detector.pattern.length=12 := List.length_ofFn
  have a (i : Fin detector.pattern.length) :
      detector.pattern.get i=Tile.Mark.symbol.testBit (11-i.val) := by
    simp only [List.get_eq_getElem,detector,List.getElem_ofFn]
  constructor
  · intro h i l
    let j : Fin detector.pattern.length := ⟨11-i,by omega⟩
    have e := h j
    rw [a,show detector.start+↑j.val= -469-↑i by unfold j;change (-480:Int)+↑(11-i:Nat)=_;omega,
        show 11-j.val=i by unfold j;simp only;omega] at e
    exact e
  intro h j
  rw [a,show detector.start+↑j.val= -469-↑(11-j.val:Nat) by change (-480:Int)+↑j.val=_;omega]
  exact h _ (by omega)

theorem enabled (v : Word) (a : List Bool) (b : Bool) :
    detector.eventually (machine.explicit.row (encode v a b)) ↔ b=true := by
  rw [installed]
  constructor
  · rintro ⟨t,h⟩
    cases b
    · exact False.elim (silent _ _ _ ((detects _).mp h))
    rfl
  intro e
  have f := (firstAt v a b _).mpr ⟨e,rfl⟩
  exact ⟨_,(detects _).mpr f.1⟩

theorem read (v : Word) (a : List Bool) (b : Bool) (t : Nat) :
    let x := machine.explicit.row (encode v a b)
    detector.fires (run x t) → (∀j<t,¬detector.fires (run x j)) →
      run x (t+3310) (-1556)=v.bit (value a) ∧
      run x (t+5390) (-2412)=(!run x (t+3310) (-1556)) ∧
      run x (t+8700) (-3499)=(!run x (t+3310) (-1556)) := by
  rw [installed]
  intro _ f g
  exact result ⟨(detects _).mp f,fun j l h => g j l ((detects _).mpr h)⟩

end Rule30.Succinct.Charge
