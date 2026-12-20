import Rule30.LampStopOctaveRoute

/- The command alphabet and the common schedule for a single register slot. -/
namespace Rule30.LampStop.Octave

def Op.parts : Op → Part × Part × Part × Part
  | .idle => (.ab,.ba,.ab,.ba)
  | .s01 => (.ab,.bc,.cb,.ba)
  | .s12 => (.ad,.da,.ab,.ba)
  | .s23 => (.ae,.ef,.fb,.ba)
  | .s34 => (.ag,.ga,.ab,.ba)
  | .r345 => (.ag,.gh,.hb,.ba)
  | .s56 => (.ai,.ia,.ab,.ba)
  | .s67 => (.ab,.bh,.hb,.ba)
  | .merge => (.aj,.ja,.ab,.ba)

def Op.one (x : Op) := x.parts.1
def Op.two (x : Op) := x.parts.2.1
def Op.three (x : Op) := x.parts.2.2.1
def Op.four (x : Op) := x.parts.2.2.2
def Op.apply (x : Op) (i : Fin 8) :=
  x.four.send (x.three.send (x.two.send (x.one.send i)))
def execute : List Op → Fin 8 → Fin 8
  | [], i => i
  | x::v, i => execute v (x.apply i)

theorem Op.fits (x : Op) :
    x.one.src=.a ∧ x.one.dst=x.two.src ∧ x.two.dst=x.three.src ∧
    x.three.dst=x.four.src ∧ x.four.dst=.a ∧
    x.one.cost+x.two.cost+x.three.cost+x.four.cost=3552 := by
  cases x <;> decide +kernel

theorem Op.ports (x : Op) (j : Int) :
    x.four.port (x.three.port (x.two.port (x.one.port j)))=j-1224 := by
  have := x.fits.2.2.2.2.2
  unfold Part.port
  omega

theorem execute_append (u v : List Op) (i : Fin 8) :
    execute (u++v) i=execute v (execute u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append,execute,ih]

end Rule30.LampStop.Octave
