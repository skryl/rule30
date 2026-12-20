import Rule30.TrackSpoolSpindleAxleDialMeterFoldRestore

/-!
The recovered trit executes arbitrary physical commands on the
recovered tape. Every intermediate controller at a command boundary
is available on this delayed orbit. Only the finite
interval that the commands consume must be restored.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Packet (Has trit)
open Ruler (frame)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

def tape (r : Int) (p : Program) : Row := fun i=>
  if i<r-↑(cells p) then decide (i%2=0) else initial r p i
def installed (x : Row) (r : Int) (p : Program) : Row := fun i=>
  if i<r then initial r p i else x i

variable {x : Row} {r : Int} {N : Nat} {v : Bool} {p : Program}

theorem exterior (r : Int) (p : Program) : Past (tape r p) (r-↑(cells p)) :=
  fun _ l=>if_pos l

theorem Loaded.setup (h : Loaded x (tape r p) r N v) (l : cells p≤N) :
    Start (installed x r p) r (key v) p ∧
      ∀i,r-↑(cells p)≤i → x i=installed x r p i := by
  refine ⟨⟨(Dial.stockReady _ _).copy (fun _ z=>if_pos z),?_⟩,?_⟩
  · intro i a
    rw [installed,if_neg (by omega)]
    exact h.2 _ a
  intro i a
  rw [installed]
  split
  next g => rw [h.1 _ (by omega) g,tape,if_neg (by omega)]
  rfl

theorem Loaded.command (h : Loaded x (tape r p) r N v) (l : cells p≤N) :
    Has (frame x (time p (key v))) (r-↑(cells p)) 16 (trit.state (finish p (key v))) := by
  obtain ⟨a,g⟩ := h.setup l
  have b : Start (installed x r p) r (key v) (p++[]) := by rwa [List.append_nil]
  have z := Start.skip p b
  intro i w
  rw [Ruler.same g _ _ (by omega)]
  exact z.reg _ w

theorem Loaded.prefix (h : Loaded x (tape r p) r N v) (l : cells p≤N)
    {u w : Program} (c : p=u++w) :
    Has (frame x (time u (key v))) (r-↑(cells u)) 16 (trit.state (finish u (key v))) := by
  subst p
  obtain ⟨a,g⟩ := h.setup l
  have z := Start.skip u a
  have b := (plus u w 0).1
  intro i d
  rw [Ruler.same g _ _ (by omega)]
  exact z.reg _ d

theorem command (p : Program) (d : Nat) {j : Int} {T : Nat}
    (h : Zero.Pending x j (T+wait (high (cells p) d) v) true) (a : 12∣T) :
    let y := board x (tape (j-144) p) j T
    let u := T+poll (high (cells p) d)
    Loaded (frame y u) (tape (j-144) p) (j-144) (cells p) (!v) ∧
    Has (frame y (u+time p (key (!v)))) (j-144-↑(cells p)) 16
      (trit.state (finish p (key (!v)))) := by
  have f := released (cells p) d h a (tape (j-144) p)
  dsimp only
  rw [Ruler.add _ (T+poll _)]
  exact ⟨f,f.command (Nat.le_refl _)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
