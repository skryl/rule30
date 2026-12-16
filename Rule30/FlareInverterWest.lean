import Rule30.FlareInverterRead

/-! Like the direct Pin, the inverter's entire initial western
preparation uses only the two boundary rays strictly before T.
In particular neither contact value nor its complement is needed
as an additional input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m : Nat}

theorem internal (h : Pin.past x t i=Pin.past y t i)
    (e : u≤t) (l : j<i-↑t+↑u) :
    run (Pin.install x t i) u j=run (Pin.install y t i) u j := by
  induction u generalizing j with
  | zero => rw [run,run,Pin.install,Pin.install,if_pos (by omega),if_pos (by omega),h]
  | succ u ih =>
    have p : ∀a : Int, a≤i-↑t+↑u+1 →
        run (Pin.install x t i) u a=run (Pin.install y t i) u a := by
      intro a g
      by_cases z : a<i-↑t+↑u
      · exact ih (by omega) z
      rw [Pin.rays _ _ _ _ _ (by omega),Pin.rays _ _ _ _ _ (by omega)]
      have f := congrFun h ⟨u,by omega⟩
      dsimp only [Pin.past,Beam.past] at f
      rcases (show a=i-↑t+↑u ∨ a=i-↑t+↑u+1 by omega) with rfl|rfl
      · exact congrArg Prod.fst f
      exact congrArg Prod.snd f
    rw [run,run,Rule30.step,Rule30.step,p _ (by omega),p _ (by omega),p _ (by omega)]

theorem outer (h : Pin.past x t i=Pin.past y t i) :
    Pin.past (Pin.sender (Pin.install x t i) (t+1) (i-1)) (t+1) (Pin.place (t+1))=
    Pin.past (Pin.sender (Pin.install y t i) (t+1) (i-1)) (t+1) (Pin.place (t+1)) := by
  funext n
  dsimp only [Pin.past,Beam.past,Pin.sender]
  rw [Beam.translate,Beam.translate,Beam.translate,Beam.translate]
  exact Prod.ext (internal h (by omega) (by unfold Pin.shift;omega))
    (internal h (by omega) (by unfold Pin.shift;omega))

theorem common (h : Pin.past x t i=Pin.past y t i) (e : j<place t-↑t) :
    connect x t i j=connect y t i j := by
  rw [connect,connect,Pin.connect,Pin.connect]
  conv => lhs;rw [Pin.install,outer h]
  conv => rhs;rw [Pin.install]
  split
  · rfl
  rw [Pin.sender,Pin.sender,Beam.east,Beam.east,Pin.install,Pin.install,geometry,
    if_pos (by unfold shift;omega),if_pos (by unfold shift;omega),h]

theorem right (x : Row) (t : Nat) (i j : Int) (g : place t-↑t≤j) :
    connect x t i j=x (j-shift t i) := by
  have h := original x t i 0 (j-shift t i) (by unfold shift;omega)
  rwa [Int.sub_add_cancel] at h

theorem left (x : Row) (t : Nat) (i j : Int) (g : j<13) :
    connect x t i j=bit (38+j) := by
  have h := (Pin.ready (t+1)).exterior (Pin.cover (Pin.install x t i) (t+1) (i-1)) (Nat.zero_le (t+1)) j g
  rw [run,show 51+39*↑(0:Nat)+(j-13)=38+j by omega] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
