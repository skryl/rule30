import Rule30.CompassBellApertureSevenSoundPortRivetRailLink

/-! Every eighth tick exposes the next two-bit instruction.
The register starts in a completely arbitrary row. The only
restriction on the target is on its position, six sites west
per instruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

abbrev Program := List Op

def evaluate : Program → Bool → Bool
  | [],r => r
  | p::ps,r => evaluate ps (act p r)

def panel : Program → Int → Row → Row
  | [],_,y => y
  | p::ps,m,y => link m p (panel ps (m-6) y)

def board (ps : Program) (m : Int) (y x : Row) := join m (panel ps m y) x

def upper : Program → Int → Row → Row
  | [],_,x => x
  | p::ps,m,x => upper ps (m-6) (output m p x)

def station (m : Int) (ps : Program) := m-6*↑ps.length
def ticks (ps : Program) := 8*ps.length

variable {m : Int} {x y : Row} {ps qs : Program} {p : Op}

theorem append (ps qs : Program) (r : Bool) :
    evaluate (ps++qs) r=evaluate qs (evaluate ps r) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,evaluate,evaluate,ih]

theorem rest (ps : Program) (p : Op) (m : Int) :
    station m (p::ps)=station (m-6) ps := by
  unfold station;rw [List.length_cons];omega

theorem duration (ps qs : Program) : ticks (ps++qs)=ticks ps+ticks qs := by
  unfold ticks;rw [List.length_append];omega

theorem outputValue (m : Int) (p : Op) (x : Row) : output m p x (m-6)=act p (x m) := by
  have e := (topReady m p).below (y:=join m (top m p) x) (fun _ h=>if_pos h)
  rw [output,e.value,join,if_neg (by omega)]

theorem storage (ps : Program) (m : Int) (x : Row) :
    upper ps m x (station m ps)=evaluate ps (x m) := by
  induction ps generalizing m x with
  | nil => simp [station,upper,evaluate]
  | cons p ps ih => rw [upper,rest,ih,outputValue,evaluate]

theorem advance (ps qs : Program) (m : Int) (y x : Row) :
    run (board (ps++qs) m y x) (ticks ps)=board qs (station m ps) y (upper ps m x) := by
  induction ps generalizing m x with
  | nil => simp [ticks,station,run,upper]
  | cons p ps ih =>
    rw [List.cons_append,board,panel,show ticks (p::ps)=8+ticks ps by
      unfold ticks;rw [List.length_cons];omega,run_add,recover,upper,rest]
    exact ih (m-6) (output m p x)

theorem arrive (ps : Program) (m : Int) (y x : Row) :
    Below (run (board ps m y x) (ticks ps)) y (station m ps) ∧
    run (board ps m y x) (ticks ps) (station m ps)=evaluate ps (x m) := by
  have e := advance ps [] m y x
  rw [List.append_nil] at e
  rw [e,board,panel,←storage]
  exact ⟨fun _ l=>if_pos l,if_neg (by omega)⟩

theorem readout (ps qs : Program) (p : Op) (m : Int) (y x : Row) :
    let z:=run (board (ps++p::qs) m y x) (ticks ps)
    Ready z (station m ps) p ∧ z (station m ps)=evaluate ps (x m) := by
  rw [advance,board,panel]
  dsimp only
  refine ⟨(ready ..).below (fun _ l=>if_pos l),?_⟩
  rw [join,if_neg (by omega),storage]

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
