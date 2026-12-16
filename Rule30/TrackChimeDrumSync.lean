import Rule30.TrackChimeDrumCycle

/-! Proof-only timestamps couple the two transfer channels to Ray.
All observations are single cells of the one unedited orbit. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word cursor line)
set_option Elab.async false
set_option maxHeartbeats 300000

variable (p : CTS.Program) (w : Word) (i : Nat)

def origin := ready p w (Cone.half p w 0) (Cone.row p w)
def station : Scene := ⟨run (Cone.row p w) (Ray.launchAt p w once i),
  Ray.east (Ray.launchAt p w once i) (-1-↑(Ray.previous p w i))⟩
def ideal : Device p := ⟨cursor p i,Cone.half p w i,tail (Cone.half p w i) (line p w i),
  station p w i⟩

theorem initial : origin p w=ideal p w 0 := by
  rw [origin,built,ideal,station,opening,
    show line p w 0=w from rfl,Ray.previous]
  have e (x : Row) (n : Nat) :
      wait ⟨x,Ray.east 0 (-1)⟩ n=⟨run x n,Ray.east n (-1)⟩ := by
    have f := Drum.exact x 0 (Ray.east 0 (-1)) n
    rw [Ray.free,Nat.zero_add,run] at f
    exact f
  simp only [e,Int.natCast_zero,Int.sub_zero]

theorem flight (n : Nat) (h : 14*Cone.half p w i≤n) :
    wait (arm (station p w i)) n=
      ⟨run (Cone.row p w) (Ray.launchAt p w once i+n),
        Ray.east (Ray.launchAt p w once i+n) (Ray.track p w i)⟩ := by
  have f := Ray.locked p w once i (Ray.launchAt p w once i+n) (by rw [sample]; omega)
  rw [Nat.add_sub_cancel_left] at f
  simp only [station,arm,Drum.exact,f]

theorem actual (n : Nat) (h : 14*Cone.half p w i≤n) :
    bit (wait (arm (station p w i)) n)=Ray.raw p w i (Ray.launchAt p w once i+n) := by
  rw [flight p w i n h]
  rfl

theorem picked : (observe p (ideal p w i)).answer=(line p w i).head? := by
  simp only [observe,ideal,contacts,Reply.answer]
  rw [actual _ _ _ _ (by omega),actual _ _ _ _ (by omega),actual _ _ _ _ (by omega)]
  let q := Cone.half p w i
  let t := Ray.launchAt p w once i
  have b : t+16*q=t+14*q+2*q := by omega
  have d : t+18*q=t+14*q+4*q := by omega
  unfold t q at b d
  rw [b,d,Ray.clear]

theorem nextStation :
    let q := Cone.half p w i
    let a := (line p w i).head?
    let u := tail q (line p w i)
    let v := send (p.rules (cursor p i)) a
    wait (arm (station p w i)) (18*q+(work a+1)*q+value v*u)=station p w (i+1) := by
  dsimp only
  rw [flight p w i _ (by omega)]
  have e := upcoming p w i
  simp only [HiddenTile.Ivy.Fifo.table,Nat.add_assoc] at e
  have g : Ray.track p w i= -1-↑(Ray.previous p w (i+1)) := by
    have := (Ray.bounds p w i).2.2
    rw [Ray.previous]
    omega
  simp only [station,e,g,Nat.add_assoc]

theorem next : advance p (ideal p w i)=ideal p w (i+1) := by
  rw [driven]
  rw [picked]
  have e := nextStation p w i
  dsimp only at e
  simp only [ideal,turns,scaling,e]
  rw [HiddenTile.Ivy.Fifo.tick,size]
  rfl

theorem located : cycle p (origin p w) i=ideal p w i := by
  induction i with
  | zero => exact initial p w
  | succ i ih => rw [cycle,ih,next]

end Rule30.TrackChime.Drum
