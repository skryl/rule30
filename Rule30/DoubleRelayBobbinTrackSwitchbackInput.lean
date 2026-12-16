import Rule30.DoubleRelayBobbinTrackSwitchbackRun
import Rule30.Front

/-! A reusable interface with one unguarded input. Its entire western
half is identical each time the controller asks for a sample. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

def lead (l h : State) := gate l h (west l h)
def inlet (l h : State) := Direct.install 574 798 cut6 (plate.clock 24) (lead l h)
def Open (l h : State) (x : Row) := LeftEq (view x 224) (inlet l h)

theorem send (a : Open l h x) :
    Ready (run x 574) (lead l h) (branch6 (x 224)) := by
  have b : Has (view x 224) 0 1 (x 224).toNat := by
    intro j v
    rw [show j=0 by omega,view,Int.natCast_zero,Int.add_zero,Int.add_zero]
    exact (by decide : ∀q : Bool,q.toNat.testBit 0=q) _
  obtain ⟨u,k,v⟩ := read6 (x 224)
  have r := Direct.transmit (t:=574) (w:=798) (z:=cut6) (c:=plate.clock 24)
    (width:=1) (input:=(x 224).toNat) (extent:=span (branch6 (x 224)))
    (output:=code (branch6 (x 224))) (x:=view x 224) (y:=lead l h) (cert:=k) ⟨a,b⟩ u v
  have e : view (run (view x 224) 574) (↑(574:Nat)-↑(798:Nat))=run x 574 := by
    funext j
    rw [Fir.view_run,view,view]
    congr 1;omega
  rw [e] at r
  exact ⟨r.base,r.word⟩

theorem short (a : Open l h x) :
    ReadyAt l h (run x 30420) (answer (x 224)) := by
  have g : Bridge.station (script l h) (branch6 (x 224))=label (answer (x 224)) :=
    decode l h .ask (x 224)
  have b := bridge (l:=l) (h:=h) (y:=west l h) (send a)
  rw [←run_add,g] at b
  exact b

theorem crop (a : ReadyAt l h x .ask) :
    Has (run x 12996) (-574) 798 cut6 := by
  have e := (ForwardLoom.B75.Diagonal.exposed (loaded a)).1
  have f := ForwardLoom.B75.Diagonal.crop e ForwardLoom.B75.Diagonal.calm
    (by have := TagRelay.Apex.range (label .ask);omega) ForwardLoom.B75.Diagonal.aligned.1
    ForwardLoom.B75.Diagonal.guard6
  intro j u
  rw [f _ u,ForwardLoom.B75.Diagonal.port,Transit.Plan.port,
    Holly.Home.Nine.frameView,←Ruler.add,Ruler.frame,start,Fir.view_run,view,←run_add]
  change run x (662+(12310+24)) (-645+(-11465-798+(0+↑j)+↑(12310+24:Nat)))=_
  congr 1 <;> omega

theorem unique (a : Has x (-574) 798 cut6) (g : LeftEq (run x 574) (lead l h)) :
    Open l h x := by
  let z : Row := fun j => if j<224 then inlet l h (j-224) else x j
  have b : Open l h z := by
    intro j u
    rw [view]
    dsimp only [z]
    rw [if_pos (by omega),show (224:Int)+j-224=j by omega]
  have e : ∀j≥(-574:Int),z j=x j := by
    intro j u
    dsimp only [z]
    split
    next m =>
      rw [inlet,Direct.install,if_neg (by omega),a (j-224+↑(798:Nat)).toNat (by omega)]
      congr 1;omega
    rfl
  have xz : z=x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,u⟩ := exists_rightmost (r:=-574) ne (fun k v=>e k (by omega))
    have lt : j< -574 := Int.lt_of_not_ge (fun v=>u.1 (e _ v))
    apply (u.after 574).1
    exact ((send b).base _ (by omega)).trans (g _ (by omega)).symm
  exact xz ▸ b

theorem exposed (a : ReadyAt l h x .ask) : Open l h (run x 12996) := by
  apply unique (crop a)
  rw [←run_add]
  exact (ForwardLoom.B75.Diagonal.returned (loaded a) (service .ask)).base

end Rule30.TrackChime.Switchback
