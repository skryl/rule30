import Rule30.PentaTollSwiftRepeatTrailInstalled

/-! Two families of phase-only highs. A short list spans the
turn boundary, and thirteen small offsets cover the clock tape. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxHeartbeats 4000000

def bridge (d : Nat) : Int :=
  let i := 870-d
  if l : i<points.length then -9614-↑d+points[i]+1 else -1

def ticking (q : Nat) : Int := -114-6*↑(q/13:Nat)+clock (q%13)

variable {x : Row}

theorem finalBlock (g : Clocks x) (k : Nat) :
    Packet.Has (run x (period*k+247)) (-9614) 9500 block := by
  intro i l
  have e := face (g k) i l
  rw [Recurrent.frame,←run_add,
    show (-9500:Int)+i-6*↑(19:Nat)= -9614+i by omega] at e
  exact e

theorem bridgeHigh (g : Clocks x) (k t d : Nat)
    (l : d≤870) (e : t+d=period*k+247) :
    -10500≤bridge d ∧ bridge d<0 ∧ run x t (bridge d)=true := by
  have b : 870-d<points.length := by rw [size];omega
  have q := read (x:=run x t) (j:= -9614-↑d) checked b (by
    rw [←run_add,size,show 871-(870-d+1)=d by omega,e,Int.sub_add_cancel]
    exact finalBlock g k)
  rw [bridge,dif_pos b]
  exact ⟨by omega,by omega,q.2⟩

theorem tickingHigh (g : Clocks x) (k q : Nat) (l : q<9841) :
    -4800≤ticking q ∧ ticking q<0 ∧ run x (period*k+(247+q)) (ticking q)=true := by
  obtain ⟨y,h⟩ := g k
  have r := high (advance h (q/13) (by omega)) (by omega) (q%13) (by omega)
  have b := r.2.2
  rw [←Recurrent.frame_add] at b
  unfold Recurrent.frame at b
  rw [Recurrent.translate,←run_add,←run_add,
    show 13*(19+q/13)+q%13=247+q by omega,
    show clock (q%13)-6*↑(19+q/13:Nat)=ticking q by unfold ticking;omega] at b
  unfold ticking
  exact ⟨by omega,by omega,b⟩

end Rule30.Penta.Toll.Swift.Trail
