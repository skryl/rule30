import Rule30.BobbinRelayRailTwinStageAndWaveRun

/-! The literal western period starts at ray 22 for every input. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

theorem firstFive {x : Tape} {n i : Nat} (hi : 0<i)
    (h : At x n (train pulse Turn.endMark i)) :
    trace x n 5=pulse.take 5 := by
  cases i with
  | zero => omega
  | succ i =>
    have g := (At.take (a:=pulse) (b:=train pulse Turn.endMark i) h).1
    exact (At.take (a:=pulse.take 5) (b:=pulse.drop 5) g).1

theorem across {x : Tape} {n : Nat} (h : trace x n 5=pulse.take 5)
    (w : Window x n 3493 Turn.after) : trace x (n+3493) 5=pulse.take 5 := by
  obtain ⟨a,d⟩ := Turn.start false false 0 (Rec.concat Turn.after 3493 Turn.stock)
  obtain ⟨v,_⟩ := Stage.unpack d
  have b := Turn.Rear.active a.backward v
  have u := firstFive (by omega) a.backward
  exact (w.sweep h).trans ((v.sweep u).symm.trans (firstFive (by omega) b))

theorem literal (p q : Bool) : Repeats (start p q Turn.stock) 22 3493 := by
  have z : Live.fits 20 (prefixBits p q) ((pulse.take 5).reverse++[])=true := by
    cases p <;> cases q <;> decide +kernel
  have h : trace (steps (start p q Turn.stock) 5) 22 5=pulse.take 5 :=
    (Live.split (Live.fits_ok (window p q Turn.stock) z)).1
  have d := (iterate p q (p && q) 0).2
  rw [ordinary,←steps_add] at d
  have f : Turn.stock=Rec.concat Turn.after 3493 Turn.stock :=
    (Stage.fixed (l:=3493) Turn.after 1).symm
  obtain ⟨w,e⟩ := Stage.unpack (d.trans f)
  have g := across h w
  change drop (steps (start p q Turn.stock) 5) (22+3493)=Turn.stock at e
  apply periodic_from
  rw [←Repeat.unpacked (pulse.take 5) (drop (start p q Turn.stock) (22+3493)),←g]
  rw [←Repeat.before,e]
  change Repeat.unscan (trace (steps (start p q Turn.stock) 5) (22+3493) 5)
    Turn.stock=_
  rw [g,start,Rec.tail]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
