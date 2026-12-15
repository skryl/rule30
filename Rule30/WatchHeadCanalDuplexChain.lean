import Rule30.WatchHeadCanalDuplexLink

/-! Each link consumes two controls. The full suffix of
operations remains independent of all previous control choices
and of the data itself. -/
namespace Rule30.Cable.Duplex
open Ferry (Below)
set_option maxRecDepth 4500

abbrev Program := List Pair

def panel : Program → Int → Row → Row
  | [], _, y => y
  | p::ps, m, y => link m p (panel ps (m-7) y)

def board (ps : Program) (m : Int) (y x : Row) := join m (panel ps m y) x

def upper : Program → Int → Row → Row
  | [], _, x => x
  | p::ps, m, x => upper ps (m-7) (east m p x)

def valid (ps : Program) := ps.all (fun p => p.1==p.2)

def station (m : Int) (ps : Program) := m-7*↑ps.length
def ticks (ps : Program) := 9*ps.length

variable {m : Int} {x y : Row} {ps qs : Program} {p : Pair}

theorem rest (ps : Program) (p : Pair) (m : Int) :
    station m (p::ps)=station (m-7) ps := by
  rw [station,station,List.length_cons];omega

theorem segment (ps qs : Program) (m : Int) :
    station m (ps++qs)=station (station m ps) qs := by
  unfold station
  rw [List.length_append];omega

theorem terminal (g : Cap y (station m ps)) : Cap (panel ps m y) m := by
  cases ps
  · simpa [panel,station] using g
  exact (ready ..).cap

theorem eastValue (m : Int) (p : Pair) (x : Row) : east m p x (m-7)=act p (x m) := by
  have e := (topReady m p).below (y:=join m (top m p) x) (fun _ h => if_pos h)
  rw [east,e.value,join,if_neg (by omega)]

theorem storage (ps : Program) (m : Int) (x : Row) :
    upper ps m x (station m ps)=(x m && valid ps) := by
  induction ps generalizing m x with
  | nil => simp [station,upper,valid]
  | cons p ps ih =>
    rw [upper,rest,ih,eastValue,act,valid,valid,List.all_cons,Bool.and_assoc]

theorem advance (ps qs : Program) (m : Int) (y x : Row)
    (h : Cap y (station m (ps++qs))) :
    run (board (ps++qs) m y x) (ticks ps)=
      board qs (station m ps) y (upper ps m x) := by
  induction ps generalizing m x with
  | nil => simp [ticks,station,run,upper]
  | cons p ps ih =>
    rw [List.cons_append,rest] at h
    rw [List.cons_append,board,panel,show ticks (p::ps)=9+ticks ps by
      unfold ticks;rw [List.length_cons];omega,run_add,recover (terminal h),upper,rest]
    exact ih (m-7) (east m p x) h

theorem arrive (ps : Program) (m : Int) (y x : Row) (h : Cap y (station m ps)) :
    Below (run (board ps m y x) (ticks ps)) y (station m ps) ∧
    run (board ps m y x) (ticks ps) (station m ps)=(x m && valid ps) := by
  have e := advance ps [] m y x (by simpa)
  rw [List.append_nil] at e
  rw [e,board,panel,←storage]
  exact ⟨fun _ l => if_pos l,if_neg (by omega)⟩

theorem readout (ps qs : Program) (p : Pair) (m : Int) (y x : Row)
    (h : Cap y (station m (ps++p::qs))) :
    let z := run (board (ps++p::qs) m y x) (ticks ps)
    read z (station m ps)=p ∧ z (station m ps)=(x m && valid ps) := by
  rw [advance _ _ _ _ _ h,board,panel]
  dsimp only
  refine ⟨((ready ..).below (fun _ l => if_pos l)).controls,?_⟩
  rw [join,if_neg (by omega),storage]

end Rule30.Cable.Duplex
